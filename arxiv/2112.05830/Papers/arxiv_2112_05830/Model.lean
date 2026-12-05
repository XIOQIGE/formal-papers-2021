module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Alistarh, Peter Davies, "Collecting
   Coupons is Faster with Friends", arXiv:2112.05830 (v1), https://arxiv.org/abs/2112.05830.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Formal Model of Distributed Coupon Collection with Random Pairwise Exchanges

Formalizes the two-phase distributed coupon collector model of Alistarh and Davies
(`arXiv:2112.05830v1`, Section 1.1):
1. A set of `m` collectors (`Fin m`) and `n` distinct coupon types (`Fin n`).
2. **Collection phase** (`r_c` rounds): each collector independently samples `r_c` coupons
   uniformly at random with replacement from `Fin n`, modeled by the uniform probability
   measure `collectionMeasure m n r_c` on `CollectionOutcome m n r_c := Fin m → Fin r_c → Fin n`.
3. **Exchanging phase** (`r_e` rounds): `r_e` independent, uniformly random pairs of distinct
   collectors `DistinctCollectorPair m` meet sequentially. In each interaction, an arbitrary
   valid pairwise exchange `ValidPairExchange` conserves the multiset of coupons held by the two
   interacting collectors while leaving all other collectors unchanged.
4. Deterministic conservation and invariance properties, plus the exact combinatorial
   characterization of unlimited exchanges (`r_e = ∞`, Section 3): an initial coupon allocation
   can be completed via a finite sequence of valid pairwise exchanges if and only if at least `m`
   total copies of each coupon type are present across all collectors.

## Main declarations

- `Papers.arxiv_2112_05830.CollectionOutcome`, `Papers.arxiv_2112_05830.collectionMeasure`,
  `Papers.arxiv_2112_05830.initialCount`: collection-phase sample space and initial coupon counts.
- `Papers.arxiv_2112_05830.HasFullCollection`, `Papers.arxiv_2112_05830.AllFullCollections`:
  individual and global completion predicates.
- `Papers.arxiv_2112_05830.DistinctCollectorPair`, `Papers.arxiv_2112_05830.ValidPairExchange`,
  `Papers.arxiv_2112_05830.ExchangeProtocol`: valid pairwise coupon-exchange protocols.
- `Papers.arxiv_2112_05830.ProtocolOutcome`, `Papers.arxiv_2112_05830.protocolMeasure`,
  `Papers.arxiv_2112_05830.runProtocol`: joint two-phase probability space and final state.
- `Papers.arxiv_2112_05830.sum_runProtocol_eq`,
  `Papers.arxiv_2112_05830.runProtocol_eq_initial_of_not_involved`,
  `Papers.arxiv_2112_05830.completable_via_exchanges_iff`: conservation of coupons, invariance
  for uninvolved collectors, and the unlimited-exchange characterization.

## Source correspondence

`PopCoupon.tex` (`arXiv:2112.05830v1`):
- Section 1.1 ("The Formal Problem Setting", lines 102–111):
  `CollectionOutcome`, `collectionMeasure`, `initialCount`, `HasFullCollection`,
  `AllFullCollections`, `DistinctCollectorPair`, `ValidPairExchange`, `ExchangeProtocol`,
  `ProtocolOutcome`, `protocolMeasure`, `runProtocol`.
- Section 3, line 168 (unlimited-exchanges equivalence): `completable_via_exchanges_iff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Finset

namespace Papers.arxiv_2112_05830

/-! ### Collection Phase -/

/-- Sample space of the collection phase: each of the `m` collectors draws `r_c` coupons
independently and uniformly from `Fin n`. -/
abbrev CollectionOutcome (m n r_c : ℕ) : Type :=
  Fin m → Fin r_c → Fin n

/-- Uniform probability measure on `CollectionOutcome m n r_c`. -/
@[expose] noncomputable def collectionMeasure (m n r_c : ℕ) : Measure (CollectionOutcome m n r_c) :=
  Measure.uniformOfFinset (Finset.univ : Finset (CollectionOutcome m n r_c))

/-- Definitional unfolding of `collectionMeasure`. -/
theorem collectionMeasure_def (m n r_c : ℕ) :
    collectionMeasure m n r_c =
      Measure.uniformOfFinset (Finset.univ : Finset (CollectionOutcome m n r_c)) :=
  rfl

/-- `collectionMeasure m n r_c` is a probability measure whenever `0 < n`. -/
instance isProbabilityMeasure_collectionMeasure (m n r_c : ℕ) [NeZero n] :
    IsProbabilityMeasure (collectionMeasure m n r_c) :=
  TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ

/-- Number of copies of coupon `α : Fin n` held by collector `v : Fin m` immediately after the
collection phase `ω : CollectionOutcome m n r_c`. -/
@[expose] def initialCount {m n r_c : ℕ} (ω : CollectionOutcome m n r_c) (v : Fin m) (α : Fin n) :
    ℕ :=
  #(Finset.univ.filter fun t : Fin r_c ↦ ω v t = α)

/-- Unfolding lemma for `initialCount`. -/
theorem initialCount_def {m n r_c : ℕ} (ω : CollectionOutcome m n r_c) (v : Fin m) (α : Fin n) :
    initialCount ω v α = #(Finset.univ.filter fun t : Fin r_c ↦ ω v t = α) :=
  rfl

/-- Collector `v` holds a full collection in allocation `s : Fin m → Fin n → ℕ` iff `v` holds
at least one copy of every coupon `α : Fin n`. -/
def HasFullCollection {m n : ℕ} (s : Fin m → Fin n → ℕ) (v : Fin m) : Prop :=
  ∀ α : Fin n, 1 ≤ s v α

@[simp]
theorem hasFullCollection_iff {m n : ℕ} (s : Fin m → Fin n → ℕ) (v : Fin m) :
    HasFullCollection s v ↔ ∀ α : Fin n, 1 ≤ s v α :=
  Iff.rfl

/-- Decidability of `HasFullCollection s v`. -/
instance instDecidableHasFullCollection {m n : ℕ} (s : Fin m → Fin n → ℕ) (v : Fin m) :
    Decidable (HasFullCollection s v) :=
  inferInstanceAs (Decidable (∀ α : Fin n, 1 ≤ s v α))

/-- Every collector holds a full collection in allocation `s : Fin m → Fin n → ℕ`. -/
def AllFullCollections {m n : ℕ} (s : Fin m → Fin n → ℕ) : Prop :=
  ∀ v : Fin m, HasFullCollection s v

@[simp]
theorem allFullCollections_iff {m n : ℕ} (s : Fin m → Fin n → ℕ) :
    AllFullCollections s ↔ ∀ v : Fin m, HasFullCollection s v :=
  Iff.rfl

/-! ### Exchanging Phase and Protocols -/

/-- Ordered pair of distinct collectors `(u, w)` with `u ≠ w`. Sampling uniformly from
`DistinctCollectorPair m` induces the exact uniform distribution over unordered pairs of distinct
collectors. -/
abbrev DistinctCollectorPair (m : ℕ) : Type :=
  {p : Fin m × Fin m // p.1 ≠ p.2}

/-- Cardinality of `DistinctCollectorPair m` is `m * (m - 1)`. -/
theorem card_distinctCollectorPair (m : ℕ) :
    Fintype.card (DistinctCollectorPair m) = m * (m - 1) := by
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2) =
      (Finset.univ : Finset (Fin m)).offDiag := by
    ext p
    simp [Finset.mem_offDiag]
  rw [hfilt, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

/-- A single-step transition `s ↦ s'` is a valid pairwise exchange between collectors `u` and `w`
if all other collectors retain their coupon counts and the combined count of each coupon held by
`u` and `w` is conserved. -/
def ValidPairExchange {m n : ℕ} (u w : Fin m) (s s' : Fin m → Fin n → ℕ) : Prop :=
  (∀ z : Fin m, z ≠ u → z ≠ w → s' z = s z) ∧
    (∀ α : Fin n, s' u α + s' w α = s u α + s w α)

/-- Unfolding lemma for `ValidPairExchange`. -/
theorem validPairExchange_iff {m n : ℕ} (u w : Fin m) (s s' : Fin m → Fin n → ℕ) :
    ValidPairExchange u w s s' ↔
      (∀ z : Fin m, z ≠ u → z ≠ w → s' z = s z) ∧
        (∀ α : Fin n, s' u α + s' w α = s u α + s w α) :=
  Iff.rfl

/-- Total copies of coupon `α` across all collectors are preserved by any `ValidPairExchange`. -/
theorem sum_eq_of_validPairExchange {m n : ℕ} {u w : Fin m} (huw : u ≠ w)
    {s s' : Fin m → Fin n → ℕ} (h : ValidPairExchange u w s s') (α : Fin n) :
    ∑ z : Fin m, s' z α = ∑ z : Fin m, s z α := by
  classical
  have h1 : ∀ z ∈ (Finset.univ.erase u).erase w, s' z α = s z α := by
    intro z hz
    simp only [Finset.mem_erase] at hz
    exact congrFun (h.1 z hz.2.1 hz.1) α
  have hw_mem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ hw_mem,
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun z ↦ s z α) (Finset.mem_univ u),
    ← Finset.add_sum_erase (Finset.univ.erase u) (fun z ↦ s z α) hw_mem,
    Finset.sum_congr rfl h1, ← add_assoc, ← add_assoc, h.2 α]

/-- A deterministic `r_e`-round pairwise exchanging protocol: at each round `t : Fin r_e`, given
the current coupon allocation `s` and the interacting pair `p`, the pair performs a valid
exchange `step t s p`. -/
structure ExchangeProtocol (m n r_e : ℕ) where
  /-- State transition at round `t` for allocation `s` and interacting pair `p`. -/
  step : Fin r_e → (Fin m → Fin n → ℕ) → DistinctCollectorPair m → (Fin m → Fin n → ℕ)
  /-- Every transition is a valid pairwise exchange between `p.1.1` and `p.1.2`. -/
  valid : ∀ (t : Fin r_e) (s : Fin m → Fin n → ℕ) (p : DistinctCollectorPair m),
    ValidPairExchange p.1.1 p.1.2 s (step t s p)

/-- Prefix execution of `ExchangeProtocol` over the first `k` rounds (`k ≤ r_e`). -/
@[expose] def execPrefix {m n r_e : ℕ} (P : ExchangeProtocol m n r_e)
    (s₀ : Fin m → Fin n → ℕ) (seq : Fin r_e → DistinctCollectorPair m) :
    (k : ℕ) → k ≤ r_e → (Fin m → Fin n → ℕ)
  | 0, _ => s₀
  | k + 1, hk =>
    P.step ⟨k, hk⟩ (execPrefix P s₀ seq k (Nat.le_of_succ_le hk)) (seq ⟨k, hk⟩)

@[simp]
theorem execPrefix_zero {m n r_e : ℕ} (P : ExchangeProtocol m n r_e)
    (s₀ : Fin m → Fin n → ℕ) (seq : Fin r_e → DistinctCollectorPair m) (h0 : 0 ≤ r_e) :
    execPrefix P s₀ seq 0 h0 = s₀ :=
  rfl

@[simp]
theorem execPrefix_succ {m n r_e : ℕ} (P : ExchangeProtocol m n r_e)
    (s₀ : Fin m → Fin n → ℕ) (seq : Fin r_e → DistinctCollectorPair m)
    (k : ℕ) (hk : k + 1 ≤ r_e) :
    execPrefix P s₀ seq (k + 1) hk =
      P.step ⟨k, hk⟩ (execPrefix P s₀ seq k (Nat.le_of_succ_le hk)) (seq ⟨k, hk⟩) :=
  rfl

/-- Joint sample space of the collection phase (`r_c` samples per collector) and the exchanging
phase (`r_e` independent random pairwise interactions). -/
abbrev ProtocolOutcome (m n r_c r_e : ℕ) : Type :=
  CollectionOutcome m n r_c × (Fin r_e → DistinctCollectorPair m)

/-- Uniform probability measure on `ProtocolOutcome m n r_c r_e`. -/
@[expose] noncomputable def protocolMeasure (m n r_c r_e : ℕ) :
    Measure (ProtocolOutcome m n r_c r_e) :=
  Measure.uniformOfFinset (Finset.univ : Finset (ProtocolOutcome m n r_c r_e))

/-- Definitional unfolding of `protocolMeasure`. -/
theorem protocolMeasure_def (m n r_c r_e : ℕ) :
    protocolMeasure m n r_c r_e =
      Measure.uniformOfFinset (Finset.univ : Finset (ProtocolOutcome m n r_c r_e)) :=
  rfl

/-- `protocolMeasure m n r_c r_e` is a probability measure whenever `0 < n` and either `r_e = 0` or
`2 ≤ m`. -/
instance isProbabilityMeasure_protocolMeasure (m n r_c r_e : ℕ)
    [NeZero n] [Nonempty (Fin r_e → DistinctCollectorPair m)] :
    IsProbabilityMeasure (protocolMeasure m n r_c r_e) :=
  TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ

/-- Final coupon allocation after executing protocol `P` on `ω : ProtocolOutcome m n r_c r_e`. -/
@[expose] def runProtocol {m n r_c r_e : ℕ} (P : ExchangeProtocol m n r_e)
    (ω : ProtocolOutcome m n r_c r_e) : Fin m → Fin n → ℕ :=
  execPrefix P (initialCount ω.1) ω.2 r_e le_rfl

/-- Unfolding lemma for `runProtocol`. -/
theorem runProtocol_def {m n r_c r_e : ℕ} (P : ExchangeProtocol m n r_e)
    (ω : ProtocolOutcome m n r_c r_e) :
    runProtocol P ω = execPrefix P (initialCount ω.1) ω.2 r_e le_rfl :=
  rfl

/-! ### Deterministic Invariants and Unlimited-Exchanges Characterization -/

/-- Conservation of total coupon counts across any valid exchange protocol. -/
theorem sum_runProtocol_eq {m n r_c r_e : ℕ} (P : ExchangeProtocol m n r_e)
    (ω : ProtocolOutcome m n r_c r_e) (α : Fin n) :
    ∑ v : Fin m, runProtocol P ω v α = ∑ v : Fin m, initialCount ω.1 v α := by
  have hrec : ∀ (k : ℕ) (hk : k ≤ r_e),
      ∑ v : Fin m, execPrefix P (initialCount ω.1) ω.2 k hk v α =
        ∑ v : Fin m, initialCount ω.1 v α := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [execPrefix_succ,
        sum_eq_of_validPairExchange (ω.2 ⟨k, hk⟩).2 (P.valid ⟨k, hk⟩ _ _),
        ih (Nat.le_of_succ_le hk)]
  exact hrec r_e le_rfl

/-- If collector `v` is not involved in any of the `r_e` pairwise interactions, then `v`'s final
coupon counts equal `v`'s initial collection-phase counts. -/
theorem runProtocol_eq_initial_of_not_involved {m n r_c r_e : ℕ}
    (P : ExchangeProtocol m n r_e) (ω : ProtocolOutcome m n r_c r_e) (v : Fin m)
    (hv : ∀ t : Fin r_e, v ≠ (ω.2 t).1.1 ∧ v ≠ (ω.2 t).1.2) :
    runProtocol P ω v = initialCount ω.1 v := by
  have hrec : ∀ (k : ℕ) (hk : k ≤ r_e),
      execPrefix P (initialCount ω.1) ω.2 k hk v = initialCount ω.1 v := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [execPrefix_succ, (P.valid ⟨k, hk⟩ _ _).1 v (hv ⟨k, hk⟩).1 (hv ⟨k, hk⟩).2,
        ih (Nat.le_of_succ_le hk)]
  exact hrec r_e le_rfl

private def deficiency {m n : ℕ} (s : Fin m → Fin n → ℕ) : ℕ :=
  ∑ v : Fin m, ∑ α : Fin n, if s v α = 0 then 1 else 0

private lemma exists_one_step_reduce_deficiency {m n : ℕ} {s : Fin m → Fin n → ℕ}
    (hsum : ∀ α : Fin n, m ≤ ∑ v : Fin m, s v α) (hnot : ¬ AllFullCollections s) :
    ∃ (p : DistinctCollectorPair m) (s' : Fin m → Fin n → ℕ),
      ValidPairExchange p.1.1 p.1.2 s s' ∧ deficiency s' < deficiency s := by
  classical
  simp only [AllFullCollections, HasFullCollection, not_forall, Nat.not_le, Nat.lt_one_iff] at hnot
  obtain ⟨v, α, hv0⟩ := hnot
  have hex_u : ∃ u : Fin m, 2 ≤ s u α := by
    by_contra! hall
    have hle1 : ∀ z : Fin m, z ≠ v → s z α ≤ 1 := fun z _ ↦ Nat.lt_succ_iff.mp (hall z)
    have hlt : ∑ z : Fin m, s z α < m := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hv0, zero_add]
      calc
        ∑ z ∈ Finset.univ.erase v, s z α ≤ ∑ _z ∈ Finset.univ.erase v, 1 :=
          Finset.sum_le_sum fun z hz ↦ hle1 z (Finset.ne_of_mem_erase hz)
        _ = m - 1 := by simp
        _ < m := Nat.sub_lt (Fin.pos v) zero_lt_one
    exact absurd (hsum α) (Nat.not_le.mpr hlt)
  obtain ⟨u, hu2⟩ := hex_u
  have huv : u ≠ v := by
    rintro rfl
    omega
  let s' : Fin m → Fin n → ℕ := fun z β ↦
    if z = u ∧ β = α then s u α - 1
    else if z = v ∧ β = α then 1
    else s z β
  refine ⟨⟨(u, v), huv⟩, s', ?_, ?_⟩
  · refine ⟨fun z hzu hzv ↦ ?_, fun β ↦ ?_⟩
    · ext β
      simp [s', hzu, hzv]
    · by_cases hβ : β = α
      · subst hβ
        simp [s', huv.symm, hv0]
        omega
      · simp [s', hβ]
  · simp only [deficiency]
    refine Finset.sum_lt_sum (fun z _ ↦ Finset.sum_le_sum fun β _ ↦ ?_) ?_
    · by_cases hzu : z = u
      · subst hzu
        by_cases hβα : β = α
        · subst hβα
          have hne0 : s z β - 1 ≠ 0 := by omega
          have hne0' : s z β ≠ 0 := by omega
          simp [s', hne0, hne0']
        · simp [s', hβα]
      · by_cases hzv : z = v
        · subst hzv
          by_cases hβα : β = α
          · subst hβα
            simp [s', huv.symm, hv0]
          · simp [s', hβα]
        · simp [s', hzu, hzv]
    · refine ⟨v, Finset.mem_univ v, Finset.sum_lt_sum (fun β _ ↦ ?_) ?_⟩
      · by_cases hβα : β = α
        · subst hβα
          simp [s', huv.symm, hv0]
        · simp [s', hβα]
      · refine ⟨α, Finset.mem_univ α, ?_⟩
        simp [s', huv.symm, hv0]

/-- Characterization of unlimited exchanges (`r_e = ∞`, Section 3): from any initial coupon
allocation `s₀`, there exists a finite valid exchange protocol completing all collections if and
only if at least `m` total copies of each coupon are present across the `m` collectors. -/
theorem completable_via_exchanges_iff {m n : ℕ} (s₀ : Fin m → Fin n → ℕ) :
    (∃ (r_e : ℕ) (P : ExchangeProtocol m n r_e) (seq : Fin r_e → DistinctCollectorPair m),
        AllFullCollections (execPrefix P s₀ seq r_e le_rfl)) ↔
      ∀ α : Fin n, m ≤ ∑ v : Fin m, s₀ v α := by
  constructor
  · rintro ⟨r_e, P, seq, hfull⟩ α
    have hsum : ∀ (k : ℕ) (hk : k ≤ r_e),
        ∑ v : Fin m, execPrefix P s₀ seq k hk v α = ∑ v : Fin m, s₀ v α := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [execPrefix_succ,
          sum_eq_of_validPairExchange (seq ⟨k, hk⟩).2 (P.valid ⟨k, hk⟩ _ _),
          ih (Nat.le_of_succ_le hk)]
    rw [← hsum r_e le_rfl]
    calc
      m = ∑ _v : Fin m, 1 := by simp
      _ ≤ ∑ v : Fin m, execPrefix P s₀ seq r_e le_rfl v α :=
          Finset.sum_le_sum fun v _ ↦ hfull v α
  · intro hsum
    have hind : ∀ (d : ℕ) (s : Fin m → Fin n → ℕ),
        (∀ α : Fin n, m ≤ ∑ v : Fin m, s v α) → deficiency s ≤ d →
        ∃ (r_e : ℕ) (P : ExchangeProtocol m n r_e) (seq : Fin r_e → DistinctCollectorPair m),
          AllFullCollections (execPrefix P s seq r_e le_rfl) := by
      intro d
      induction d with
      | zero =>
        intro s _ hd0
        refine ⟨0, ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩, fun t ↦ Fin.elim0 t, ?_⟩
        intro v α
        by_contra! hlt
        have hs0 : s v α = 0 := Nat.lt_one_iff.mp hlt
        have hpos : 1 ≤ deficiency s := by
          let f : Fin m → Fin n → ℕ := fun z β ↦ if s z β = 0 then 1 else 0
          have hdef_eq : deficiency s = ∑ z : Fin m, ∑ β : Fin n, f z β := rfl
          rw [hdef_eq]
          calc
            1 = f v α := by simp [f, hs0]
            _ ≤ ∑ β : Fin n, f v β :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
            _ ≤ ∑ z : Fin m, ∑ β : Fin n, f z β :=
                Finset.single_le_sum (f := fun z ↦ ∑ β : Fin n, f z β)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
        omega
      | succ d ih =>
        intro s hs hsd
        by_cases hfull : AllFullCollections s
        · exact ⟨0, ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩, fun t ↦ Fin.elim0 t, hfull⟩
        · obtain ⟨p₀, s₁, hval₀, hlt_def⟩ := exists_one_step_reduce_deficiency hs hfull
          have hs₁ : ∀ α : Fin n, m ≤ ∑ v : Fin m, s₁ v α := by
            intro α
            rw [sum_eq_of_validPairExchange p₀.2 hval₀ α]
            exact hs α
          obtain ⟨r, P', seq', hdone⟩ := ih s₁ hs₁ (by omega)
          let P : ExchangeProtocol m n (r + 1) :=
            { step := fun t s_cur q ↦
                Fin.cases (if q = p₀ ∧ s_cur = s then s₁ else s_cur)
                  (fun t' ↦ P'.step t' s_cur q) t
              valid := fun t ↦
                Fin.cases
                  (fun s_cur q ↦ by
                    by_cases hq : q = p₀ ∧ s_cur = s
                    · rcases hq with ⟨rfl, rfl⟩
                      simpa using hval₀
                    · simp [hq, ValidPairExchange])
                  (fun t' s_cur q ↦ P'.valid t' s_cur q) t }
          let seq : Fin (r + 1) → DistinctCollectorPair m := Fin.cases p₀ seq'
          have hpref : ∀ (k : ℕ) (hk : k ≤ r),
              execPrefix P s seq (k + 1) (Nat.succ_le_succ hk) =
                execPrefix P' s₁ seq' k hk := by
            intro k hk
            induction k with
            | zero =>
              simp [P, seq]
            | succ k ihk =>
              rw [execPrefix_succ, ihk (Nat.le_of_succ_le hk)]
              rfl
          refine ⟨r + 1, P, seq, ?_⟩
          rw [hpref r le_rfl]
          exact hdone
    exact hind (deficiency s₀) s₀ hsum le_rfl

end Papers.arxiv_2112_05830
