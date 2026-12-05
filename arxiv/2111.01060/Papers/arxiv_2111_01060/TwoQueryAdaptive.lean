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
# Two-Query Adaptive-to-Non-Adaptive Reduction and Private-Key Bounds

This module formalizes the $q = 2$ Katz--Trevisan adaptive-to-non-adaptive decoder reduction for
public-key, private-key, and channel-on-average insdel LDCs, together with the fundamental
length and noise-rate bounds (`n ≤ m` and `δ < 1 / 2`) for private-key insdel LDCs, adapted from
Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for Locally Decodable and
Correctable Codes for Insertions and Deletions* (`arXiv:2111.01060`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01060.QueryTree.evalZero`, `Papers.arxiv_2111_01060.treeToNonAdaptive2`,
  `Papers.arxiv_2111_01060.adaptToNonAdaptive2`: Deterministic and randomized Katz--Trevisan
  reduction for $q = 2$ Boolean query trees.
* `Papers.arxiv_2111_01060.nonAdaptiveDecProb_adaptToNonAdaptive2`: Exact success probability
  identity $1/4 + \frac{1}{2}\Pr[\mathrm{eval}(y) = b]$.
* `Papers.arxiv_2111_01060.isNonAdaptiveInsdelLDC_of_isInsdelLDC_two`,
  `Papers.arxiv_2111_01060.isNonAdaptivePrivKey_of_privKey_two`,
  `Papers.arxiv_2111_01060.isNonAdaptiveChannel_of_channel_two`: Reductions for public-key,
  private-key, and channel-on-average $2$-query decoders.
* `Papers.arxiv_2111_01060.privKey_le_length_of_lt_half`,
  `Papers.arxiv_2111_01060.privKey_delta_lt_half`: Collision-counting length bound `n ≤ m` and
  empty-word deletion bound `δ < 1 / 2` for private-key insdel LDCs.

## Source correspondence

* Adaptive-to-non-adaptive reduction (`intro.tex:117-119`, footnote 1) ↔ `adaptToNonAdaptive2`,
  `isNonAdaptiveInsdelLDC_of_isInsdelLDC_two`, `isNonAdaptivePrivKey_of_privKey_two`,
  `isNonAdaptiveChannel_of_channel_two`.
* Private-key coding bounds (`appendix.tex:16-20`) ↔ `privKey_le_length_of_lt_half`,
  `privKey_delta_lt_half`.
-/

public section

namespace Papers.arxiv_2111_01060

open Finset

/-! ### Katz--Trevisan $q = 2$ adaptive-to-non-adaptive reduction -/

/-- Extract the unique output of a depth-`0` `QueryTree`. -/
def QueryTree.evalZero {α β : Type*} {m' : ℕ} : QueryTree α β m' 0 → β
  | .leaf out => out

private theorem QueryTree.evalZero_eq_eval {α β : Type*} {m' : ℕ} (t : QueryTree α β m' 0)
    (y : Fin m' → α) :
    t.evalZero = t.eval y := by
  cases t with
  | leaf out => rw [QueryTree.eval_leaf]; rfl

private def queryTreeView {α β : Type*} {m' : ℕ} :
    {q : ℕ} → QueryTree α β m' q → β ⊕ (Fin m' × (α → QueryTree α β m' (q - 1)))
  | _, .leaf out => Sum.inl out
  | _ + 1, .query idx next => Sum.inr (idx, next)

/-- Deterministic non-adaptive simulation of a depth-`2` Boolean `QueryTree` using guessed first
answer `g` and fallback output `c`. -/
def treeToNonAdaptive2 {m' : ℕ} (t : QueryTree Bool Bool m' 2) (g c : Bool) :
    NonAdaptiveRule Bool Bool m' 2 :=
  match queryTreeView t with
  | Sum.inl out =>
    ⟨∅, (Finset.card_empty (α := Fin m')).le.trans (by decide), fun _ ↦ if g then out else c⟩
  | Sum.inr (idx₁, next₁) =>
    match queryTreeView (next₁ g) with
    | Sum.inl out =>
      ⟨{idx₁}, (Finset.card_singleton idx₁).le.trans (by decide), fun v ↦
        if v ⟨idx₁, Finset.mem_singleton_self idx₁⟩ = g then out else c⟩
    | Sum.inr (idx₂, next₂) =>
      ⟨{idx₁, idx₂}, (Finset.card_insert_le idx₁ {idx₂}).trans
        (Nat.succ_le_succ (Finset.card_singleton idx₂).le), fun v ↦
        if v ⟨idx₁, Finset.mem_insert_self idx₁ {idx₂}⟩ = g then
          (next₂ (v ⟨idx₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self idx₂)⟩)).evalZero
        else c⟩

private theorem treeToNonAdaptive2_eval {m' : ℕ} (t : QueryTree Bool Bool m' 2) (g c : Bool)
    (y : Fin m' → Bool) :
    (treeToNonAdaptive2 t g c).eval y =
      if (match queryTreeView t with | Sum.inl _ => g | Sum.inr (idx₁, _) => y idx₁ == g)
        then t.eval y else c := by
  cases t with
  | leaf out =>
    simp only [treeToNonAdaptive2, queryTreeView, NonAdaptiveRule.eval_mk, QueryTree.eval_leaf]
  | query idx₁ next₁ =>
    by_cases hgy : y idx₁ = g
    · subst hgy
      cases h : next₁ (y idx₁) with
      | leaf out =>
        rw [NonAdaptiveRule.eval_def]
        dsimp only [treeToNonAdaptive2, queryTreeView]
        rw [h]
        dsimp only [queryTreeView]
        simp only [↓reduceIte, beq_self_eq_true]
        rw [QueryTree.eval_query, h, QueryTree.eval_leaf]
      | query idx₂ next₂ =>
        rw [NonAdaptiveRule.eval_def]
        dsimp only [treeToNonAdaptive2, queryTreeView]
        rw [h]
        dsimp only [queryTreeView]
        simp only [↓reduceIte, beq_self_eq_true]
        rw [QueryTree.eval_query, h, QueryTree.eval_query]
        exact QueryTree.evalZero_eq_eval _ y
    · cases h : next₁ g with
      | leaf out =>
        rw [NonAdaptiveRule.eval_def]
        dsimp only [treeToNonAdaptive2, queryTreeView]
        rw [h]
        simp [hgy]
      | query idx₂ next₂ =>
        rw [NonAdaptiveRule.eval_def]
        dsimp only [treeToNonAdaptive2, queryTreeView]
        rw [h]
        simp [hgy]

/-- Randomized Katz--Trevisan reduction sending a distribution over depth-`2` Boolean decision trees
to a distribution over non-adaptive `2`-query rules. -/
noncomputable def adaptToNonAdaptive2 {m' : ℕ} (μ : PMF (QueryTree Bool Bool m' 2)) :
    PMF (NonAdaptiveRule Bool Bool m' 2) :=
  μ.bind fun t ↦ (uniformFintype (Bool × Bool)).map fun gc ↦ treeToNonAdaptive2 t gc.1 gc.2

theorem nonAdaptiveDecProb_adaptToNonAdaptive2 {m' : ℕ} (μ : PMF (QueryTree Bool Bool m' 2))
    (y : Fin m' → Bool) (b : Bool) :
    nonAdaptiveDecProb (adaptToNonAdaptive2 μ) y b = 1 / 4 + (1 / 2) * treeDecProb μ y b := by
  classical
  rw [nonAdaptiveDecProb_def, treeDecProb_def, pmfEventProb_eq_toReal_tsum,
    pmfEventProb_eq_toReal_tsum]
  have hmap_lhs : (∑' r : NonAdaptiveRule Bool Bool m' 2,
      if r.eval y = b then adaptToNonAdaptive2 μ r else 0) =
      ((adaptToNonAdaptive2 μ).map fun r ↦ decide (r.eval y = b)) true := by
    rw [PMF.map_apply]
    refine tsum_congr fun r ↦ ?_
    by_cases h : r.eval y = b <;> simp [h]
  have hmap_rhs : (∑' t : QueryTree Bool Bool m' 2, if t.eval y = b then μ t else 0) =
      (μ.map fun t ↦ decide (t.eval y = b)) true := by
    rw [PMF.map_apply]
    refine tsum_congr fun t ↦ ?_
    by_cases h : t.eval y = b <;> simp [h]
  rw [hmap_lhs, hmap_rhs]
  dsimp only [adaptToNonAdaptive2]
  rw [PMF.map_bind]
  have hinner : ∀ t : QueryTree Bool Bool m' 2,
      ((((uniformFintype (Bool × Bool)).map fun gc ↦
          treeToNonAdaptive2 t gc.1 gc.2).map fun r ↦ decide (r.eval y = b)) true) =
        (1 / 4 : ENNReal) +
          (1 / 2 : ENNReal) * (if t.eval y = b then (1 : ENNReal) else 0) := fun t ↦ by
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans (∑ g : Bool, ∑ c : Bool,
      if (if (match queryTreeView t with
            | Sum.inl _ => g
            | Sum.inr (idx₁, _) => y idx₁ == g) then t.eval y else c) = b then
        (4 : ENNReal)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [Function.comp_apply]
      simp only [treeToNonAdaptive2_eval, uniformFintype_apply, Fintype.card_prod,
        Fintype.card_bool]
      by_cases h1 : (if (match queryTreeView t with
            | Sum.inl _ => g
            | Sum.inr (idx₁, _) => y idx₁ == g) then t.eval y else c) = b
      · simp [h1]
      · simp [h1]
    · have h44 : (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
        rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
          ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv]
        norm_num
      cases t with
      | leaf out =>
        dsimp only [queryTreeView]
        rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        cases out <;> cases b <;> simp [one_div, h44] <;> ring
      | query idx₁ next₁ =>
        dsimp only [queryTreeView]
        rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        by_cases hy : y idx₁ = true
        · simp only [hy, beq_self_eq_true, Bool.true_beq, ↓reduceIte, Bool.false_eq_true]
          by_cases he : (QueryTree.query idx₁ next₁).eval y = b
          · cases b <;> simp [he, one_div, h44] <;> ring
          · cases b <;> simp [he, one_div]
        · have hyf : y idx₁ = false := Bool.eq_false_iff.mpr hy
          simp only [hyf, beq_self_eq_true, Bool.false_beq, ↓reduceIte]
          by_cases he : (QueryTree.query idx₁ next₁).eval y = b
          · cases b <;> simp [he, one_div, h44]
          · cases b <;> simp [he, one_div]
  have hbind : (((μ.bind fun t ↦
      ((uniformFintype (Bool × Bool)).map fun gc ↦
        treeToNonAdaptive2 t gc.1 gc.2).map fun r ↦ decide (r.eval y = b))) true) =
      (1 / 4 : ENNReal) +
        (1 / 2 : ENNReal) * (μ.map fun t ↦ decide (t.eval y = b)) true := by
    rw [PMF.bind_apply]
    simp_rw [hinner, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    congr 1
    rw [PMF.map_apply]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    by_cases heq : t.eval y = b <;> simp [heq, mul_comm, eq_comm]
  rw [hbind, ENNReal.toReal_add (by norm_num) (ENNReal.mul_ne_top (by norm_num)
    ((PMF.map _ _).apply_ne_top true)), ENNReal.toReal_mul]
  norm_num

/-- Any `(2, δ, ε)` adaptive binary insdel LDC is a `(2, δ, ε / 2)` non-adaptive insdel LDC. -/
theorem isNonAdaptiveInsdelLDC_of_isInsdelLDC_two {δ ε : ℝ} {n m : ℕ}
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsInsdelLDC 2 δ ε C) :
    IsNonAdaptiveInsdelLDC 2 δ (ε / 2) C := by
  rw [isInsdelLDC_def] at hC
  rw [isNonAdaptiveInsdelLDC_def]
  obtain ⟨Dec, hDec⟩ := hC
  refine ⟨fun m' i ↦ adaptToNonAdaptive2 (Dec m' i), fun x {m'} y hy i ↦ ?_⟩
  rw [nonAdaptiveDecProb_adaptToNonAdaptive2]
  have h1 := hDec x y hy i
  linarith

/-- Any `(2, δ, ε)` adaptive private-key insdel LDC gives a `(2, δ, ε / 2)` non-adaptive
private-key insdel LDC with identical encoder and fooling-probability bound `μ_err`. -/
theorem isNonAdaptivePrivKey_of_privKey_two {Key : Type*} {δ ε μ_err : ℝ} {n m : ℕ}
    {S : PrivKeyScheme Key Bool n m 2} (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err) :
    ∃ S_na : NonAdaptivePrivKeyScheme Key Bool n m 2,
      S_na.keyDist = S.keyDist ∧ S_na.enc = S.enc ∧
      IsNonAdaptivePrivKeyInsdelLDCAtError S_na δ (ε / 2) μ_err := by
  classical
  let S_na : NonAdaptivePrivKeyScheme Key Bool n m 2 :=
    { keyDist := S.keyDist
      enc := S.enc
      dec := fun R m' i ↦ adaptToNonAdaptive2 (S.dec R m' i) }
  refine ⟨S_na, rfl, rfl, (isNonAdaptivePrivKeyInsdelLDCAtError_def _ _ _ _).mpr
    ((isPrivKeyInsdelLDCAtError_def _ _ _ _).mpr fun A x ↦ ?_)⟩
  have hEq : ∀ R (w : Σ m' : ℕ, Fin m' → Bool),
      decide (IsFoolingWord S_na.toPrivKeyScheme δ (ε / 2) x R w) =
        decide (IsFoolingWord S δ ε x R w) := fun R w ↦ by
    congr 1
    rw [isFoolingWord_def, isFoolingWord_def]
    simp only [S_na, NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc,
      NonAdaptivePrivKeyScheme.toPrivKeyScheme_dec, treeDecProb_toAdaptive,
      nonAdaptiveDecProb_adaptToNonAdaptive2]
    refine propext (and_congr Iff.rfl (exists_congr fun i ↦ ?_))
    constructor <;> intro h <;> linarith
  have hpriv : privKeyFoolProb S_na.toPrivKeyScheme δ (ε / 2) A x =
      privKeyFoolProb S δ ε A x := by
    rw [privKeyFoolProb_def, privKeyFoolProb_def]
    simp_rw [NonAdaptivePrivKeyScheme.toPrivKeyScheme_keyDist,
      NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc, hEq]
    dsimp only [S_na]
  rw [hpriv]
  exact (isPrivKeyInsdelLDCAtError_def _ _ _ _).mp hS A x

/-- Any `(2, ε)` adaptive channel-on-average LDC is a `(2, ε / 2)` non-adaptive channel-on-average
LDC for the same channel `Ch`. -/
theorem isNonAdaptiveChannel_of_channel_two {ε : ℝ} {n m : ℕ} {Ch : BoolChannel m}
    {C : (Fin n → Bool) → (Fin m → Bool)} (hC : IsChannelLDCOnAverage 2 ε Ch C) :
    IsNonAdaptiveChannelLDCOnAverage 2 (ε / 2) Ch C := by
  rw [isChannelLDCOnAverage_def] at hC
  rw [isNonAdaptiveChannelLDCOnAverage_def]
  obtain ⟨Dec, hDec⟩ := hC
  refine ⟨fun m' i ↦ adaptToNonAdaptive2 (Dec m' i), fun i ↦ ?_⟩
  simp_rw [nonAdaptiveDecProb_adaptToNonAdaptive2]
  have hsum_Ch : ∀ x : Fin n → Bool, ∑ y : Fin m → Bool, (Ch (C x) y).toReal = 1 := fun x ↦ by
    have hts := (Ch (C x)).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun y _ ↦ (Ch (C x)).apply_ne_top y), hts, ENNReal.toReal_one]
  have hrew : ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
      (Ch (C x) y).toReal * (1 / 4 + (1 / 2) * treeDecProb (Dec m i) y (x i)) =
      1 / 4 + (1 / 2) * (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
        (Ch (C x) y).toReal * treeDecProb (Dec m i) y (x i)) := by
    have hinner : ∀ x : Fin n → Bool,
        (∑ y : Fin m → Bool,
          (Ch (C x) y).toReal * (1 / 4 + (1 / 2) * treeDecProb (Dec m i) y (x i))) =
          1 / 4 + (1 / 2) * ∑ y : Fin m → Bool,
            (Ch (C x) y).toReal * treeDecProb (Dec m i) y (x i) := fun x ↦ by
      have h1 : ∀ y : Fin m → Bool,
          (Ch (C x) y).toReal * (1 / 4 + (1 / 2) * treeDecProb (Dec m i) y (x i)) =
            (Ch (C x) y).toReal * (1 / 4) +
              (1 / 2) * ((Ch (C x) y).toReal * treeDecProb (Dec m i) y (x i)) := fun y ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_Ch x, one_mul]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← Finset.mul_sum]
    have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h2n]
    ring
  rw [hrew]
  linarith [hDec i]

/-! ### Private-key parameter and length bounds -/

/-- For any `(q, δ, ε)` private-key insdel LDC with `0 ≤ δ`, `0 < ε`, and fooling probability
`μ_err < 1 / 2`, the message length satisfies `n ≤ m`. -/
theorem privKey_le_length_of_lt_half {Key : Type*} {q n m : ℕ} {δ ε μ_err : ℝ}
    {S : PrivKeyScheme Key Bool n m q} (hδ : 0 ≤ δ) (hε : 0 < ε) (hμ : μ_err < 1 / 2)
    (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err) :
    n ≤ m := by
  classical
  rw [isPrivKeyInsdelLDCAtError_def] at hS
  by_contra hmn
  have hlt : m < n := Nat.lt_of_not_ge hmn
  let A_id : PrivKeyAdversary Bool n m := fun _ s ↦ PMF.pure ⟨m, s⟩
  let foolFn (x : Fin n → Bool) (R : Key) : ℝ :=
    if ∃ i : Fin n, treeDecProb (S.dec R m i) (S.enc R x) (x i) < 1 / 2 + ε then 1 else 0
  have hts_x : ∀ x : Fin n → Bool,
      ∑' R : Key, (S.keyDist R).toReal * foolFn x R ≤ μ_err := fun x ↦ by
    have hx := hS A_id x
    rw [privKeyFoolProb_def] at hx
    have hrew : (((S.keyDist.bind fun R ↦ (A_id x (S.enc R x)).map fun w ↦
          decide (IsFoolingWord S δ ε x R w))) true).toReal =
        ∑' R : Key, (S.keyDist R).toReal * foolFn x R := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun R ↦
        ENNReal.mul_ne_top (S.keyDist.apply_ne_top R) ((PMF.map _ _).apply_ne_top true))]
      refine tsum_congr fun R ↦ ?_
      rw [ENNReal.toReal_mul]
      congr 1
      dsimp only [A_id, foolFn]
      rw [PMF.pure_map, PMF.pure_apply]
      have hins : (insdelDist (List.ofFn (S.enc R x)) (List.ofFn (S.enc R x)) : ℝ) ≤
          δ * (2 * (m : ℝ)) := by
        rw [insdelDist_self, Nat.cast_zero]; positivity
      by_cases hf : ∃ i : Fin n, treeDecProb (S.dec R m i) (S.enc R x) (x i) < 1 / 2 + ε
      · have hfw : IsFoolingWord S δ ε x R ⟨m, S.enc R x⟩ :=
          (isFoolingWord_def _ _ _ _ _ _).mpr ⟨hins, hf⟩
        simp only [hf, hfw, decide_true, ↓reduceIte, ENNReal.toReal_one]
      · have hfw : ¬ IsFoolingWord S δ ε x R ⟨m, S.enc R x⟩ :=
          fun h ↦ hf ((isFoolingWord_def _ _ _ _ _ _).mp h).2
        simp only [hf, hfw, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    rwa [hrew] at hx
  have hsumm_x : ∀ x : Fin n → Bool,
      Summable fun R : Key ↦ (S.keyDist R).toReal * foolFn x R := fun x ↦ by
    have hmu : Summable fun R : Key ↦ (S.keyDist R).toReal :=
      ENNReal.summable_toReal (by rw [S.keyDist.tsum_coe]; exact ENNReal.one_ne_top)
    exact hmu.of_nonneg_of_le
      (fun R ↦ mul_nonneg ENNReal.toReal_nonneg (by dsimp only [foolFn]; split_ifs <;> norm_num))
      (fun R ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by dsimp only [foolFn]; split_ifs <;> norm_num))
  have hgood_card : ∀ R : Key,
      (2 : ℝ) ^ n - (2 : ℝ) ^ m ≤ ∑ x : Fin n → Bool, foolFn x R := fun R ↦ by
    let Good := Finset.univ.filter fun x : Fin n → Bool ↦
      ¬ ∃ i : Fin n, treeDecProb (S.dec R m i) (S.enc R x) (x i) < 1 / 2 + ε
    have hinj : Set.InjOn (S.enc R) (Good : Set (Fin n → Bool)) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      ext i
      by_contra hne
      have h1 : 1 / 2 + ε ≤ treeDecProb (S.dec R m i) (S.enc R x₁) (x₁ i) :=
        not_lt.mp (fun hlt ↦ hx₁.2 ⟨i, hlt⟩)
      have h2 : 1 / 2 + ε ≤ treeDecProb (S.dec R m i) (S.enc R x₁) (x₂ i) := by
        rw [hEq]; exact not_lt.mp (fun hlt ↦ hx₂.2 ⟨i, hlt⟩)
      linarith [treeDecProb_add_le_one_of_ne (S.dec R m i) (S.enc R x₁) hne]
    have hle_good : Good.card ≤ 2 ^ m := by
      calc
        Good.card = (Good.image (S.enc R)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin m → Bool) := Finset.card_le_univ _
        _ = 2 ^ m := by simp
    have hsum_eq : (∑ x : Fin n → Bool, foolFn x R) = ((Goodᶜ).card : ℝ) := by
      have h1 : ∀ x : Fin n → Bool,
          foolFn x R + (if x ∈ Good then (1 : ℝ) else 0) = 1 := fun x ↦ by
        dsimp only [foolFn, Good]
        by_cases hx : ∃ i, treeDecProb (S.dec R m i) (S.enc R x) (x i) < 1 / 2 + ε
        · have hnot : x ∉ Finset.univ.filter (fun x : Fin n → Bool ↦
              ¬ ∃ i : Fin n, treeDecProb (S.dec R m i) (S.enc R x) (x i) < 1 / 2 + ε) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]; exact hx
          simp only [hx, hnot, ↓reduceIte, add_zero]
        · have hmem : x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
              ¬ ∃ i : Fin n, treeDecProb (S.dec R m i) (S.enc R x) (x i) < 1 / 2 + ε) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
          simp only [hx, hmem, ↓reduceIte, zero_add]
      have htot := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ h1 x
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_one] at htot
      rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        Nat.cast_sub (Finset.card_le_univ Good |>.trans_eq (by simp)), Nat.cast_pow, Nat.cast_ofNat]
      have hcg : (∑ x : Fin n → Bool, if x ∈ Good then (1 : ℝ) else 0) = (Good.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      linarith
    rw [hsum_eq, Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_sub (Finset.card_le_univ Good |>.trans_eq (by simp)), Nat.cast_pow, Nat.cast_ofNat]
    have hle_goodR : (Good.card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hle_good
    linarith
  have hts_mu : ∑' R : Key, (S.keyDist R).toReal = 1 := by
    have hts := S.keyDist.tsum_coe
    rw [← ENNReal.tsum_toReal_eq (fun R ↦ S.keyDist.apply_ne_top R), hts, ENNReal.toReal_one]
  have hsumm_mu : Summable fun R : Key ↦ (S.keyDist R).toReal :=
    ENNReal.summable_toReal (by rw [S.keyDist.tsum_coe]; exact ENNReal.one_ne_top)
  have hlow : 1 - (2 : ℝ) ^ m / (2 : ℝ) ^ n ≤
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑' R : Key, (S.keyDist R).toReal * foolFn x R := by
    rw [← Summable.tsum_finsetSum (fun x _ ↦ hsumm_x x), ← tsum_mul_left]
    have hterm : ∀ R : Key,
        (S.keyDist R).toReal * (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ n) ≤
          ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (S.keyDist R).toReal * foolFn x R := fun R ↦ by
      rw [← Finset.mul_sum, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      calc
        1 - (2 : ℝ) ^ m / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n - (2 : ℝ) ^ m) := by
          field_simp [h2n.ne']
        _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, foolFn x R :=
          mul_le_mul_of_nonneg_left (hgood_card R) (by positivity)
    have hsumm_rhs : Summable fun R : Key ↦
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (S.keyDist R).toReal * foolFn x R :=
      (summable_sum fun x _ ↦ hsumm_x x).mul_left _
    have hts_le := (hsumm_mu.mul_right _).tsum_le_tsum hterm hsumm_rhs
    rwa [tsum_mul_right, hts_mu, one_mul] at hts_le
  have hup : ((2 : ℝ) ^ n)⁻¹ *
      ∑ x : Fin n → Bool, ∑' R : Key, (S.keyDist R).toReal * foolFn x R ≤ μ_err := by
    calc
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑' R : Key, (S.keyDist R).toReal * foolFn x R
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ _x : Fin n → Bool, μ_err :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hts_x x) (by positivity)
      _ = μ_err := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n]
  have hpow_le : (2 : ℕ) ^ (m + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hlt
  have hpowR : 2 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by
    have : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast hpow_le
    linarith [show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by ring]
  have hdiv : (2 : ℝ) ^ m / (2 : ℝ) ^ n ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]; linarith
  linarith

/-- Any `(q, δ, ε)` private-key insdel LDC with `1 ≤ n`, `0 < ε`, and `μ_err < 1 / 2` satisfies
`δ < 1 / 2`. -/
theorem privKey_delta_lt_half {Key : Type*} {q n m : ℕ} {δ ε μ_err : ℝ}
    {S : PrivKeyScheme Key Bool n m q} (hn : 1 ≤ n) (hε : 0 < ε) (hμ : μ_err < 1 / 2)
    (hS : IsPrivKeyInsdelLDCAtError S δ ε μ_err) :
    δ < 1 / 2 := by
  classical
  rw [isPrivKeyInsdelLDCAtError_def] at hS
  by_contra hge
  have hδ : 1 / 2 ≤ δ := le_of_not_gt hge
  let A_empty : PrivKeyAdversary Bool n m := fun _ _ ↦ PMF.pure ⟨0, Fin.elim0⟩
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  let i₀ : Fin n := ⟨0, hn⟩
  have hins : ∀ R x, (insdelDist (List.ofFn (S.enc R x))
      (List.ofFn (Fin.elim0 : Fin 0 → Bool)) : ℝ) ≤ δ * (2 * (m : ℝ)) := fun R x ↦ by
    rw [List.ofFn_zero, insdelDist_nil_right, List.length_ofFn]
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by exact_mod_cast Nat.zero_le m]
  have hfool_or : ∀ R : Key,
      IsFoolingWord S δ ε x₀ R ⟨0, Fin.elim0⟩ ∨ IsFoolingWord S δ ε x₁ R ⟨0, Fin.elim0⟩ :=
    fun R ↦ by
      by_contra hnot
      push Not at hnot
      have h1 : 1 / 2 + ε ≤ treeDecProb (S.dec R 0 i₀) Fin.elim0 false :=
        not_lt.mp (fun hlt ↦
          hnot.1 ((isFoolingWord_def _ _ _ _ _ _).mpr ⟨hins R x₀, ⟨i₀, hlt⟩⟩))
      have h2 : 1 / 2 + ε ≤ treeDecProb (S.dec R 0 i₀) Fin.elim0 true :=
        not_lt.mp (fun hlt ↦
          hnot.2 ((isFoolingWord_def _ _ _ _ _ _).mpr ⟨hins R x₁, ⟨i₀, hlt⟩⟩))
      have hsum := treeDecProb_add_le_one_of_ne (S.dec R 0 i₀) Fin.elim0 (by decide : false ≠ true)
      linarith
  have heval : ∀ x : Fin n → Bool,
      privKeyFoolProb S δ ε A_empty x =
        ∑' R : Key, (S.keyDist R).toReal *
          if IsFoolingWord S δ ε x R ⟨0, Fin.elim0⟩ then 1 else 0 := fun x ↦ by
    rw [privKeyFoolProb_def, PMF.bind_apply, ENNReal.tsum_toReal_eq (fun R ↦
      ENNReal.mul_ne_top (S.keyDist.apply_ne_top R) ((PMF.map _ _).apply_ne_top true))]
    refine tsum_congr fun R ↦ ?_
    rw [ENNReal.toReal_mul]
    congr 1
    dsimp only [A_empty]
    rw [PMF.pure_map, PMF.pure_apply]
    by_cases h : IsFoolingWord S δ ε x R ⟨0, Fin.elim0⟩ <;> simp [h]
  have hsumm : ∀ x : Fin n → Bool,
      Summable fun R : Key ↦ (S.keyDist R).toReal *
        if IsFoolingWord S δ ε x R ⟨0, Fin.elim0⟩ then 1 else 0 := fun x ↦ by
    have hmu : Summable fun R : Key ↦ (S.keyDist R).toReal :=
      ENNReal.summable_toReal (by rw [S.keyDist.tsum_coe]; exact ENNReal.one_ne_top)
    exact hmu.of_nonneg_of_le
      (fun R ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      (fun R ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
  have hmu_sum : ∑' R : Key, (S.keyDist R).toReal = 1 := by
    have hts := S.keyDist.tsum_coe
    rw [← ENNReal.tsum_toReal_eq (fun R ↦ S.keyDist.apply_ne_top R), hts, ENNReal.toReal_one]
  have hsumm_mu : Summable fun R : Key ↦ (S.keyDist R).toReal :=
    ENNReal.summable_toReal (by rw [S.keyDist.tsum_coe]; exact ENNReal.one_ne_top)
  have hge1 : 1 ≤ privKeyFoolProb S δ ε A_empty x₀ + privKeyFoolProb S δ ε A_empty x₁ := by
    rw [heval x₀, heval x₁, ← (hsumm x₀).tsum_add (hsumm x₁)]
    have hpt : ∀ R : Key, (S.keyDist R).toReal ≤
        (S.keyDist R).toReal * (if IsFoolingWord S δ ε x₀ R ⟨0, Fin.elim0⟩ then 1 else 0) +
        (S.keyDist R).toReal * (if IsFoolingWord S δ ε x₁ R ⟨0, Fin.elim0⟩ then 1 else 0) :=
      fun R ↦ by
        rcases hfool_or R with h | h <;>
          simp [h] <;> split_ifs <;> linarith [ENNReal.toReal_nonneg (a := S.keyDist R)]
    have hle := hsumm_mu.tsum_le_tsum hpt ((hsumm x₀).add (hsumm x₁))
    rwa [hmu_sum] at hle
  linarith [hS A_empty x₀, hS A_empty x₁]

end Papers.arxiv_2111_01060
