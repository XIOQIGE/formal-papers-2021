module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05886.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Erdős–Rényi Random Hypergraph Space and Probability Bounds

Defines the probability upper bounds `p1`, `p2Term`, `p2` and the finite Erdős–Rényi `r`-uniform
hypergraph space `G^(r)(n, p₀)` with its induced relational structures `hypergraphStruct H`, exact
marginal probabilities, union bounds, and Markov edge-count bound (Section 4.1 of Albert Atserias
and Víctor Dalmau, *Promise Constraint Satisfaction and Width*, `arXiv:2107.05886`).
-/

public section

namespace Papers.arxiv_2107_05886

/-! ### Probability Bounds `p₁` and `p₂` -/

/-- Upper bound `p₁(r, d, n, q) = q^n exp(-dn / (r^r q^{r-1}))` on `Pr[I → T]`
(Section 4.1, `main.tex:1286`). -/
@[expose] noncomputable def p1 (r : ℕ) (d : ℝ) (n q : ℕ) : ℝ :=
  (q : ℝ) ^ n * Real.exp (-d * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)))

/-- Single summand of `p₂(r, d, n, α, β)` at vertex count `v` (`main.tex:1288-1289`). -/
@[expose] noncomputable def p2Term (r : ℕ) (d : ℝ) (n : ℕ) (β : ℝ) (v : ℕ) : ℝ :=
  (((n : ℝ) / (v : ℝ)) ^ (1 - ((r - 1 : ℕ) : ℝ) * β) * d ^ β *
    Real.exp (1 + ((r + 1 : ℕ) : ℝ) * β) * (r : ℝ) ^ (-(r : ℝ) * β) * β ^ (-β)) ^ v

/-- Upper bound `p₂(r, d, n, α, β)` on the probability that `I` fails to be `(α, β)`-sparse
(Section 4.1, `main.tex:1287-1289`). -/
@[expose] noncomputable def p2 (r : ℕ) (d : ℝ) (n : ℕ) (α β : ℝ) : ℝ :=
  ∑ v ∈ Finset.Icc 1 ⌊α * (n : ℝ)⌋₊, p2Term r d n β v

theorem p2Term_nonneg {r n v : ℕ} {d β : ℝ} (hd : 0 ≤ d) (hβ : 0 ≤ β) :
    0 ≤ p2Term r d n β v := by
  dsimp only [p2Term]
  positivity

/-- Power factorization of `p1`: `p₁(r, d, n, q) = (q · exp(-d / (r^r q^{r-1})))^n`. -/
theorem p1_eq_pow (r : ℕ) (d : ℝ) (n q : ℕ) :
    p1 r d n q = ((q : ℝ) * Real.exp (-d / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)))) ^ n := by
  dsimp only [p1]
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

/-- Upper-bound characterization of `p1` from a per-factor exponential bound. -/
theorem le_p1_of_exp_le {r n q : ℕ} {d x : ℝ}
    (h : x ≤ (q : ℝ) ^ n * Real.exp (-d * (n : ℝ) / ((r : ℝ) ^ r * (q : ℝ) ^ (r - 1)))) :
    x ≤ p1 r d n q :=
  h

/-- Upper bound on `p2Term` from a base upper bound. -/
theorem p2Term_le_pow {r n v : ℕ} {d β B : ℝ} (hd : 0 ≤ d) (hβ : 0 ≤ β)
    (hB : ((n : ℝ) / (v : ℝ)) ^ (1 - ((r - 1 : ℕ) : ℝ) * β) * d ^ β *
      Real.exp (1 + ((r + 1 : ℕ) : ℝ) * β) * (r : ℝ) ^ (-(r : ℝ) * β) * β ^ (-β) ≤ B) :
    p2Term r d n β v ≤ B ^ v := by
  dsimp only [p2Term]
  exact pow_le_pow_left₀ (by positivity) hB v

/-- Lower bound on `p2Term` from a base lower bound. -/
theorem pow_le_p2Term {r n v : ℕ} {d β B : ℝ} (hBnn : 0 ≤ B)
    (hB : B ≤ ((n : ℝ) / (v : ℝ)) ^ (1 - ((r - 1 : ℕ) : ℝ) * β) * d ^ β *
      Real.exp (1 + ((r + 1 : ℕ) : ℝ) * β) * (r : ℝ) ^ (-(r : ℝ) * β) * β ^ (-β)) :
    B ^ v ≤ p2Term r d n β v := by
  dsimp only [p2Term]
  exact pow_le_pow_left₀ hBnn hB v

/-! ### Erdős–Rényi `r`-Uniform Hypergraph Space -/

/-- An `r`-element subset of `Fin n`, i.e., a potential hyperedge of an `r`-uniform hypergraph on
`n` vertices. -/
abbrev EdgeType (n r : ℕ) : Type :=
  {C : Finset (Fin n) // C.card = r}

/-- A realization of an `r`-uniform hypergraph on `Fin n`, represented by its edge indicator. -/
abbrev HypergraphState (n r : ℕ) : Type :=
  EdgeType n r → Bool

/-- Canonical strictly increasing ordering of the `r` vertices in an `r`-element subset `e`. -/
@[expose] def edgeOrderTuple {n r : ℕ} (e : EdgeType n r) : Fin r → Fin n :=
  e.1.orderEmbOfFin e.2

theorem edgeOrderTuple_injective {n r : ℕ} (e : EdgeType n r) :
    Function.Injective (edgeOrderTuple e) :=
  (e.1.orderEmbOfFin e.2).injective

theorem edgeOrderTuple_range {n r : ℕ} (e : EdgeType n r) :
    Finset.univ.image (edgeOrderTuple e) = e.1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, edgeOrderTuple]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem e.1 e.2 i
  · intro hx
    have hmem : x ∈ Set.range (e.1.orderEmbOfFin e.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    rcases hmem with ⟨i, hi⟩
    exact ⟨i, hi⟩

theorem edgeOrderTuple_inj {n r : ℕ} {e₁ e₂ : EdgeType n r}
    (h : edgeOrderTuple e₁ = edgeOrderTuple e₂) : e₁ = e₂ := by
  apply Subtype.ext
  rw [← edgeOrderTuple_range e₁, ← edgeOrderTuple_range e₂, h]

/-- The single-relation structure `I(H)` associated to a hypergraph `H : HypergraphState n r`,
containing `edgeOrderTuple e` for each edge `e` with `H e = true`. -/
@[expose] def hypergraphStruct {n r : ℕ} (H : HypergraphState n r) :
    RelStructure (singleRelSig r) (Fin n) :=
  RelStructure.ofSingleRel {t | ∃ e : EdgeType n r, H e = true ∧ t = edgeOrderTuple e}

theorem mem_hypergraphStruct_rel {n r : ℕ} {H : HypergraphState n r} {t : Fin r → Fin n} :
    t ∈ (hypergraphStruct H).rel () ↔ ∃ e : EdgeType n r, H e = true ∧ t = edgeOrderTuple e :=
  Iff.rfl

theorem card_hypergraphStruct_rel {n r : ℕ} (H : HypergraphState n r) :
    Nat.card ((hypergraphStruct H).rel ()) =
      (Finset.univ.filter fun e : EdgeType n r ↦ H e = true).card := by
  let eEquiv : {e : EdgeType n r // e ∈ Finset.univ.filter fun e : EdgeType n r ↦ H e = true} ≃
      (hypergraphStruct H).rel () :=
    Equiv.ofBijective
      (fun e ↦ ⟨edgeOrderTuple e.1, ⟨e.1, (Finset.mem_filter.mp e.2).2, rfl⟩⟩)
      ⟨fun a b hab ↦ Subtype.ext (edgeOrderTuple_inj (congrArg Subtype.val hab)),
       fun ⟨t, e, he, hteq⟩ ↦ ⟨⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩,
         Subtype.ext hteq.symm⟩⟩
  rw [← Nat.card_congr eEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Product Bernoulli weight of a hypergraph `H` under edge probability `p₀`. -/
def erWeight (n r : ℕ) (p0 : ℝ) (H : HypergraphState n r) : ℝ :=
  ∏ e : EdgeType n r, if H e then p0 else 1 - p0

/-- Probability of an event `E` in the Erdős–Rényi random `r`-uniform hypergraph `G^(r)(n, p₀)`. -/
noncomputable def erProb (n r : ℕ) (p0 : ℝ) (E : Set (HypergraphState n r)) : ℝ := by
  classical
  exact ∑ H ∈ Finset.univ.filter (· ∈ E), erWeight n r p0 H

/-- Rewrite `erProb` using any `DecidablePred` instance for membership in `E`. -/
private theorem erProb_eq_sum {n r : ℕ} (p0 : ℝ) (E : Set (HypergraphState n r))
    [DecidablePred (· ∈ E)] :
    erProb n r p0 E = ∑ H ∈ Finset.univ.filter (· ∈ E), erWeight n r p0 H := by
  unfold erProb
  congr 1
  ext H
  simp

theorem erWeight_nonneg {n r : ℕ} {p0 : ℝ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (H : HypergraphState n r) : 0 ≤ erWeight n r p0 H := by
  refine Finset.prod_nonneg fun e _ ↦ ?_
  split_ifs <;> linarith

theorem erProb_nonneg {n r : ℕ} {p0 : ℝ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (E : Set (HypergraphState n r)) : 0 ≤ erProb n r p0 E := by
  classical
  rw [erProb_eq_sum]
  exact Finset.sum_nonneg fun H _ ↦ erWeight_nonneg hp0 hp1 H

theorem erProb_univ {n r : ℕ} (p0 : ℝ) : erProb n r p0 Set.univ = 1 := by
  classical
  rw [erProb_eq_sum]
  have hfilt : (Finset.univ.filter fun H : HypergraphState n r ↦ H ∈ (Set.univ : Set _)) =
      Finset.univ := by
    ext H; simp
  rw [hfilt]
  have h := Fintype.prod_sum (fun (_ : EdgeType n r) (b : Bool) ↦ if b then p0 else 1 - p0)
  have hrhs : (∏ _e : EdgeType n r, ∑ b : Bool, if b then p0 else 1 - p0) = 1 := by
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    simp
  rw [hrhs] at h
  exact h.symm

theorem erProb_mono {n r : ℕ} {p0 : ℝ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    {E₁ E₂ : Set (HypergraphState n r)} (hsub : E₁ ⊆ E₂) :
    erProb n r p0 E₁ ≤ erProb n r p0 E₂ := by
  classical
  rw [erProb_eq_sum, erProb_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun H _ _ ↦ erWeight_nonneg hp0 hp1 H)
  intro H hH
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
  exact hsub hH

theorem erProb_le_one {n r : ℕ} {p0 : ℝ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (E : Set (HypergraphState n r)) : erProb n r p0 E ≤ 1 := by
  calc
    erProb n r p0 E ≤ erProb n r p0 Set.univ := erProb_mono hp0 hp1 (Set.subset_univ E)
    _ = 1 := erProb_univ p0

theorem erProb_union_le {n r : ℕ} {p0 : ℝ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (E₁ E₂ : Set (HypergraphState n r)) :
    erProb n r p0 (E₁ ∪ E₂) ≤ erProb n r p0 E₁ + erProb n r p0 E₂ := by
  classical
  rw [erProb_eq_sum, erProb_eq_sum, erProb_eq_sum]
  set s₁ := Finset.univ.filter fun H : HypergraphState n r ↦ H ∈ E₁
  set s₂ := Finset.univ.filter fun H : HypergraphState n r ↦ H ∈ E₂
  have hsub : (Finset.univ.filter fun H : HypergraphState n r ↦ H ∈ E₁ ∪ E₂) ⊆ s₁ ∪ s₂ := by
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union, Finset.mem_union,
      s₁, s₂] at hH ⊢
    exact hH
  have hle1 : ∑ H ∈ Finset.univ.filter (fun H : HypergraphState n r ↦ H ∈ E₁ ∪ E₂),
      erWeight n r p0 H ≤ ∑ H ∈ s₁ ∪ s₂, erWeight n r p0 H :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun H _ _ ↦ erWeight_nonneg hp0 hp1 H)
  have huni := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := erWeight n r p0)
  have hinter : 0 ≤ ∑ H ∈ s₁ ∩ s₂, erWeight n r p0 H :=
    Finset.sum_nonneg fun H _ ↦ erWeight_nonneg hp0 hp1 H
  linarith

theorem erProb_biUnion_le {n r : ℕ} {p0 : ℝ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    {ι : Type*} (s : Finset ι) (E : ι → Set (HypergraphState n r)) :
    erProb n r p0 (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, erProb n r p0 (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [erProb_eq_sum]
    simp
  | @insert a s has ih =>
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ (⋃ i ∈ s, E i) := by
      ext H; simp
    rw [hunion, Finset.sum_insert has]
    exact (erProb_union_le hp0 hp1 _ _).trans (add_le_add le_rfl ih)

/-- Exact marginal probability of an event depending only on the edges in a subset `S`. -/
private theorem erProb_depends_on_subset {n r : ℕ} (p0 : ℝ) (S : Finset (EdgeType n r))
    (P : (S → Bool) → Prop) [DecidablePred P] :
    erProb n r p0 {H | P (fun e : S ↦ H e.1)} =
      ∑ f ∈ Finset.univ.filter P, ∏ e : S, if f e then p0 else 1 - p0 := by
  classical
  let eSplit : HypergraphState n r ≃ (S → Bool) × ({e : EdgeType n r // e ∉ S} → Bool) :=
    { toFun := fun H ↦ (fun e ↦ H e.1, fun e ↦ H e.1)
      invFun := fun p e ↦ if he : e ∈ S then p.1 ⟨e, he⟩ else p.2 ⟨e, he⟩
      left_inv := fun H ↦ by ext e; by_cases he : e ∈ S <;> simp [he]
      right_inv := fun ⟨f, g⟩ ↦ by
        ext ⟨e, he⟩
        · simp [he]
        · simp [he] }
  have hwSplit : ∀ H : HypergraphState n r,
      erWeight n r p0 H =
        (∏ e : S, if H e.1 then p0 else 1 - p0) *
        (∏ e : {e : EdgeType n r // e ∉ S}, if H e.1 then p0 else 1 - p0) := by
    intro H
    dsimp only [erWeight]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : EdgeType n r ↦ e ∈ S)]
    congr 1
    · refine Finset.prod_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; simp
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      · intro _ _; rfl
    · refine Finset.prod_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; simp
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨e, he⟩ _; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      · intro _ _; rfl
  let A := Finset.univ.filter P
  let B : Finset ({e : EdgeType n r // e ∉ S} → Bool) := Finset.univ
  have hsumB : ∑ g ∈ B, ∏ e : {e : EdgeType n r // e ∉ S}, (if g e then p0 else 1 - p0) = 1 := by
    have h := Fintype.prod_sum
      (fun (_ : {e : EdgeType n r // e ∉ S}) (b : Bool) ↦ if b then p0 else 1 - p0)
    have h1 : (∏ _e : {e : EdgeType n r // e ∉ S}, ∑ b : Bool, if b then p0 else 1 - p0) = 1 := by
      refine Finset.prod_eq_one fun _ _ ↦ by simp
    rw [h1] at h
    exact h.symm
  rw [erProb_eq_sum]
  calc
    ∑ H ∈ Finset.univ.filter (fun H ↦ H ∈ {H | P (fun e : S ↦ H e.1)}), erWeight n r p0 H
        = ∑ p ∈ A ×ˢ B,
            (∏ e : S, if p.1 e then p0 else 1 - p0) *
            (∏ e : {e : EdgeType n r // e ∉ S}, if p.2 e then p0 else 1 - p0) := by
          refine Finset.sum_bij (fun H _ ↦ eSplit H) ?_ ?_ ?_ ?_
          · intro H hH
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hH
            simp [A, B, eSplit, hH]
          · intro H₁ _ H₂ _ h; exact eSplit.injective h
          · intro ⟨f, g⟩ hfg
            simp only [Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
              true_and] at hfg
            refine ⟨eSplit.symm (f, g), ?_, eSplit.apply_symm_apply (f, g)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
            have h1 : (fun e : S ↦ eSplit.symm (f, g) e.1) = f := by
              ext ⟨e, he⟩; simp [eSplit, he]
            rw [h1]
            exact hfg.1
          · intro H _
            exact hwSplit H
    _ = (∑ f ∈ A, ∏ e : S, if f e then p0 else 1 - p0) *
          (∑ g ∈ B, ∏ e : {e : EdgeType n r // e ∉ S}, if g e then p0 else 1 - p0) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
    _ = ∑ f ∈ A, ∏ e : S, if f e then p0 else 1 - p0 := by rw [hsumB, mul_one]

/-- Probability that no edge in `S` is present equals `(1 - p₀)^|S|`. -/
theorem erProb_all_false {n r : ℕ} (p0 : ℝ) (S : Finset (EdgeType n r)) :
    erProb n r p0 {H | ∀ e ∈ S, H e = false} = (1 - p0) ^ S.card := by
  classical
  have hset : {H : HypergraphState n r | ∀ e ∈ S, H e = false} =
      {H | ∀ e : S, H e.1 = false} := by
    ext H; simp
  rw [hset, erProb_depends_on_subset p0 S (fun f : S → Bool ↦ ∀ e : S, f e = false)]
  have hfilt : (Finset.univ.filter fun f : S → Bool ↦ ∀ e : S, f e = false) = {fun _ ↦ false} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ funext h, fun h e ↦ congrFun h e⟩
  rw [hfilt, Finset.sum_singleton]
  simp

/-- Probability that exactly `i` edges in `S` are present equals
`C(|S|, i) p₀^i (1 - p₀)^{|S|-i}`. -/
theorem erProb_count_eq {n r : ℕ} (p0 : ℝ) (S : Finset (EdgeType n r)) (i : ℕ) :
    erProb n r p0 {H | (S.filter fun e ↦ H e = true).card = i} =
      (S.card.choose i : ℝ) * p0 ^ i * (1 - p0) ^ (S.card - i) := by
  classical
  have hcard_eq : ∀ H : HypergraphState n r,
      (S.filter fun e ↦ H e = true).card = (Finset.univ.filter fun e : S ↦ H e.1 = true).card := by
    intro H
    refine Finset.card_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).1⟩) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he.2
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro ⟨e, heS⟩ he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨e, Finset.mem_filter.mpr ⟨heS, he⟩, rfl⟩
  have hset : {H : HypergraphState n r | (S.filter fun e ↦ H e = true).card = i} =
      {H | (Finset.univ.filter fun e : S ↦ H e.1 = true).card = i} := by
    ext H; simp [hcard_eq H]
  rw [hset, erProb_depends_on_subset p0 S
    (fun f : S → Bool ↦ (Finset.univ.filter fun e : S ↦ f e = true).card = i)]
  have hterm : ∀ f ∈ Finset.univ.filter (fun f : S → Bool ↦
      (Finset.univ.filter fun e : S ↦ f e = true).card = i),
      (∏ e : S, if f e then p0 else 1 - p0) = p0 ^ i * (1 - p0) ^ (S.card - i) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let T := Finset.univ.filter fun e : S ↦ f e = true
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : S ↦ f e = true)]
    have h1 : ∏ e ∈ T, (if f e then p0 else 1 - p0) = p0 ^ i := by
      have hcongr : ∏ e ∈ T, (if f e then p0 else 1 - p0) = ∏ _e ∈ T, p0 := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        simp [(Finset.mem_filter.mp he).2]
      rw [hcongr, Finset.prod_const, hf]
    have h2 : ∏ e ∈ Finset.univ.filter (fun e : S ↦ ¬ f e = true),
        (if f e then p0 else 1 - p0) = (1 - p0) ^ (S.card - i) := by
      have hcongr : ∏ e ∈ Finset.univ.filter (fun e : S ↦ ¬ f e = true),
          (if f e then p0 else 1 - p0) =
          ∏ _e ∈ Finset.univ.filter (fun e : S ↦ ¬ f e = true), (1 - p0) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne : f e ≠ true := (Finset.mem_filter.mp he).2
        simp [hne]
      rw [hcongr, Finset.prod_const]
      have hcard_compl : (Finset.univ.filter fun e : S ↦ ¬ f e = true).card = S.card - i := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S))
          (fun e : S ↦ f e = true)
        simp only [Finset.card_univ, Fintype.card_coe] at htot
        omega
      rw [hcard_compl]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 1
  have hcard_filt : (Finset.univ.filter fun f : S → Bool ↦
      (Finset.univ.filter fun e : S ↦ f e = true).card = i).card = S.card.choose i := by
    have hbij : (Finset.univ.filter fun f : S → Bool ↦
        (Finset.univ.filter fun e : S ↦ f e = true).card = i).card =
        (Finset.powersetCard i (Finset.univ : Finset S)).card := by
      refine Finset.card_bij (fun f _ ↦ Finset.univ.filter fun e : S ↦ f e = true) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf⟩
      · intro f₁ _ f₂ _ heq
        ext e
        have hmem : e ∈ Finset.univ.filter (fun e : S ↦ f₁ e = true) ↔
            e ∈ Finset.univ.filter (fun e : S ↦ f₂ e = true) := by rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases hf₁ : f₁ e <;> cases hf₂ : f₂ e <;> simp_all
      · intro A hA
        rw [Finset.mem_powersetCard] at hA
        refine ⟨fun e ↦ decide (e ∈ A), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          have hAeq : (Finset.univ.filter fun e : S ↦ e ∈ A) = A := by ext e; simp
          rw [hAeq]
          exact hA.2
        · ext e; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
  exact_mod_cast hcard_filt

/-- Probability that at least `m₀` edges in `S` are present. -/
theorem erProb_count_ge {n r : ℕ} (p0 : ℝ) (S : Finset (EdgeType n r)) (m0 : ℕ) :
    erProb n r p0 {H | m0 ≤ (S.filter fun e ↦ H e = true).card} =
      ∑ i ∈ Finset.Icc m0 S.card, (S.card.choose i : ℝ) * p0 ^ i * (1 - p0) ^ (S.card - i) := by
  classical
  have hunion : {H : HypergraphState n r | m0 ≤ (S.filter fun e ↦ H e = true).card} =
      ⋃ i ∈ Finset.Icc m0 S.card, {H | (S.filter fun e ↦ H e = true).card = i} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · intro h
      exact ⟨(S.filter fun e ↦ H e = true).card, ⟨h, Finset.card_filter_le S _⟩, rfl⟩
    · rintro ⟨i, ⟨hi, _⟩, heq⟩
      omega
  rw [hunion, erProb_eq_sum]
  have hdisj : (Finset.univ.filter fun H : HypergraphState n r ↦
      H ∈ ⋃ i ∈ Finset.Icc m0 S.card, {H | (S.filter fun e ↦ H e = true).card = i}) =
      (Finset.Icc m0 S.card).biUnion (fun i ↦
        Finset.univ.filter fun H : HypergraphState n r ↦
          H ∈ {H | (S.filter fun e ↦ H e = true).card = i}) := by
    ext H; simp
  rw [hdisj, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← erProb_eq_sum]
    exact erProb_count_eq p0 S i
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro H hHi hHj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hHi hHj
    exact hij (hHi.symm.trans hHj)

/-- Markov bound on the total number of edges in `G^(r)(n, p₀)`. -/
theorem erProb_total_edges_gt_le {n r : ℕ} {p0 M : ℝ} (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (hM : 0 < M) :
    erProb n r p0 {H | M < ((Finset.univ.filter fun e : EdgeType n r ↦ H e = true).card : ℝ)} ≤
      (n.choose r : ℝ) * p0 / M := by
  classical
  -- First compute `E[#edges] = C(n, r) * p0`.
  have hexp : ∑ H : HypergraphState n r,
      erWeight n r p0 H * ((Finset.univ.filter fun e : EdgeType n r ↦ H e = true).card : ℝ) =
      (n.choose r : ℝ) * p0 := by
    have hcard_sum : ∀ H : HypergraphState n r,
        ((Finset.univ.filter fun e : EdgeType n r ↦ H e = true).card : ℝ) =
          ∑ e : EdgeType n r, if H e = true then (1 : ℝ) else 0 := fun H ↦ by
      simp [Finset.sum_boole]
    calc
      ∑ H : HypergraphState n r,
          erWeight n r p0 H * ((Finset.univ.filter fun e : EdgeType n r ↦ H e = true).card : ℝ)
          = ∑ H : HypergraphState n r,
              ∑ e : EdgeType n r, erWeight n r p0 H * (if H e = true then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun H _ ↦ by rw [hcard_sum H, Finset.mul_sum]
      _ = ∑ e : EdgeType n r,
            ∑ H : HypergraphState n r, erWeight n r p0 H * (if H e = true then (1 : ℝ) else 0) :=
            Finset.sum_comm
      _ = ∑ _e : EdgeType n r, p0 := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have heq : ∑ H : HypergraphState n r,
                erWeight n r p0 H * (if H e = true then (1 : ℝ) else 0) =
                erProb n r p0
                  {H | (({e} : Finset (EdgeType n r)).filter fun e' ↦ H e' = true).card = 1} := by
              rw [erProb_eq_sum]
              have hfilt : (Finset.univ.filter fun H : HypergraphState n r ↦
                  H ∈ {H | (({e} : Finset _).filter (fun e' ↦ H e' = true)).card = 1}) =
                  Finset.univ.filter fun H : HypergraphState n r ↦ H e = true := by
                ext H
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
                cases hHe : H e <;> simp [Finset.filter_singleton, hHe]
              rw [hfilt, Finset.sum_filter]
              refine Finset.sum_congr rfl fun H _ ↦ by split_ifs <;> simp
            rw [heq, erProb_count_eq p0 {e} 1]
            simp
      _ = (Fintype.card (EdgeType n r) : ℝ) * p0 := by simp
      _ = (n.choose r : ℝ) * p0 := by
            congr 1
            have hcard : Fintype.card (EdgeType n r) = n.choose r := by
              have hbij : Fintype.card (EdgeType n r) =
                  (Finset.powersetCard r (Finset.univ : Finset (Fin n))).card := by
                rw [← Fintype.card_coe]
                refine Fintype.card_congr
                  { toFun := fun e ↦ ⟨e.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, e.2⟩⟩
                    invFun := fun e ↦ ⟨e.1, (Finset.mem_powersetCard.mp e.2).2⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
              rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact_mod_cast hcard
  rw [le_div_iff₀ hM]
  rw [erProb_eq_sum, Finset.sum_mul]
  calc
    ∑ H ∈ Finset.univ.filter (fun H : HypergraphState n r ↦
        H ∈ {H | M < ((Finset.univ.filter fun e ↦ H e = true).card : ℝ)}),
        erWeight n r p0 H * M
        ≤ ∑ H ∈ Finset.univ.filter (fun H : HypergraphState n r ↦
            H ∈ {H | M < ((Finset.univ.filter fun e ↦ H e = true).card : ℝ)}),
            erWeight n r p0 H *
              ((Finset.univ.filter fun e : EdgeType n r ↦ H e = true).card : ℝ) := by
          refine Finset.sum_le_sum fun H hH ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hH
          exact mul_le_mul_of_nonneg_left hH.le (erWeight_nonneg hp0 hp1 H)
    _ ≤ ∑ H : HypergraphState n r,
          erWeight n r p0 H *
            ((Finset.univ.filter fun e : EdgeType n r ↦ H e = true).card : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun H _ _ ↦ ?_
          exact mul_nonneg (erWeight_nonneg hp0 hp1 H) (Nat.cast_nonneg _)
    _ = (n.choose r : ℝ) * p0 := hexp

end Papers.arxiv_2107_05886
