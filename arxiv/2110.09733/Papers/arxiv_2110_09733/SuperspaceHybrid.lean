module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Papers.arxiv_2110_09733.SchurNoCloning
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(C, D)` Superspace Hybrid and `L²`-BBBV Constant-Probability Query Lower Bound

This module establishes Stage 2 of the unconditional proof of Aaronson–Christiano [AC12,
Theorem 25]:

* Dual subspace oracle `acOracle A` and superspace hybrid oracle `acOracleCD C D`.
* General `L²`-BBBV telescoping (`norm_runValue_sub_le`, `norm_sq_valueOracle_sub_le`).
* `ac12_sqrt_prob_le` and `ac12_constant_prob_query_bound`: for `d ≥ 8`, any `T`-query algorithm
  achieving average cloning probability `p ≥ 1/2` over random `d`-subspaces of `ℤ₂^{2d}` satisfies
  `2^d ≤ 16384 * T^2`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Matrix Cslib.Quantum
open scoped BigOperators

/-! ### Dual subspace oracle and `L²`-BBBV telescoping -/

/-- Dual subspace membership oracle `(O_A, O_{A⊥}) : Bool × ℤ₂ⁿ → Bool`. -/
noncomputable def acOracle {n : ℕ} (A : SubspaceZ2 n) : Bool × Vec n → Bool :=
  fun q => if q.1 then subspaceOracle (orthComplement A) q.2 else subspaceOracle A q.2

theorem acOracle_false {n : ℕ} (A : SubspaceZ2 n) (x : Vec n) :
    acOracle A (false, x) = subspaceOracle A x := by
  simp [acOracle]

theorem acOracle_true {n : ℕ} (A : SubspaceZ2 n) (x : Vec n) :
    acOracle A (true, x) = subspaceOracle (orthComplement A) x := by
  simp [acOracle]

/-- Superspace hybrid oracle `(O_C, O_D) : Bool × ℤ₂ⁿ → Bool`. -/
noncomputable def acOracleCD {n : ℕ} (C D : SubspaceZ2 n) : Bool × Vec n → Bool :=
  fun q => if q.1 then subspaceOracle D q.2 else subspaceOracle C q.2

/-- General `L²`-BBBV telescoping bound for `runValue` comparing two oracles `f` and `g`. -/
theorem norm_runValue_sub_le {ι α V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W)
    (ψ₀ : ValueState ι V W) (f g : ι → α) (T : ℕ) :
    ‖runValue step U ψ₀ f T - runValue step U ψ₀ g T‖ ≤
      ∑ t ∈ Finset.range T,
        ‖valueOracle step f (runValue step U ψ₀ f t) -
          valueOracle step g (runValue step U ψ₀ f t)‖ := by
  induction T with
  | zero => simp [runValue]
  | succ T ih =>
    rw [Finset.sum_range_succ]
    change ‖U (T + 1) (valueOracle step f (runValue step U ψ₀ f T)) -
        U (T + 1) (valueOracle step g (runValue step U ψ₀ g T))‖ ≤ _
    rw [← map_sub, (U (T + 1)).norm_map]
    have htri := norm_add_le
      (valueOracle step f (runValue step U ψ₀ f T) - valueOracle step g (runValue step U ψ₀ f T))
      (valueOracle step g (runValue step U ψ₀ f T) - valueOracle step g (runValue step U ψ₀ g T))
    have heq : (valueOracle step f (runValue step U ψ₀ f T) -
        valueOracle step g (runValue step U ψ₀ f T)) +
      (valueOracle step g (runValue step U ψ₀ f T) -
        valueOracle step g (runValue step U ψ₀ g T)) =
      valueOracle step f (runValue step U ψ₀ f T) -
        valueOracle step g (runValue step U ψ₀ g T) := by abel
    rw [heq, ← map_sub, (valueOracle step g).norm_map] at htri
    linarith

/-- Squared norm of `(valueOracle step f - valueOracle step g) φ` bounded by `4` times the total
query weight on disagreeing inputs `q` where `f q ≠ g q`. -/
theorem norm_sq_valueOracle_sub_le {ι α V W : Type*} [Fintype ι] [Fintype V] [Fintype W]
    [DecidableEq α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (f g : ι → α) (φ : ValueState ι V W) :
    ‖valueOracle step f φ - valueOracle step g φ‖ ^ 2 ≤
      4 * ∑ q : ι, if f q ≠ g q then ‖querySlice q φ‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun q _ => ?_
  by_cases hfg : f q = g q
  · simp only [hfg, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
    have h0 : ∑ x : V × W, ‖(valueOracle step f φ - valueOracle step g φ).ofLp (q, x)‖ ^ 2 = 0 := by
      refine sum_eq_zero fun ⟨v, w⟩ _ => ?_
      simp [PiLp.sub_apply, valueOracle_apply, hfg]
    linarith
  · simp only [ne_eq, hfg, not_false_eq_true, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    have hsum_w : ∑ v : V, ∑ w : W,
        ‖(valueOracle step f φ - valueOracle step g φ).ofLp (q, v, w)‖ ^ 2 =
        ∑ w : W, ‖step (f q) (WithLp.toLp 2 fun v' => φ.ofLp (q, v', w)) -
          step (g q) (WithLp.toLp 2 fun v' => φ.ofLp (q, v', w))‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun v _ => ?_
      simp [PiLp.sub_apply, valueOracle_apply]
    rw [hsum_w]
    have hq_norm : ‖querySlice q φ‖ ^ 2 =
        ∑ w : W, ‖(WithLp.toLp 2 fun v' : V => φ.ofLp (q, v', w) : EuclideanSpace ℂ V)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    rw [hq_norm, mul_sum]
    refine sum_le_sum fun w _ => ?_
    set u : EuclideanSpace ℂ V := WithLp.toLp 2 fun v' => φ.ofLp (q, v', w)
    have htri : ‖step (f q) u - step (g q) u‖ ≤ 2 * ‖u‖ := by
      calc ‖step (f q) u - step (g q) u‖
          ≤ ‖step (f q) u‖ + ‖step (g q) u‖ := norm_sub_le _ _
        _ = ‖u‖ + ‖u‖ := by rw [(step (f q)).norm_map, (step (g q)).norm_map]
        _ = 2 * ‖u‖ := by ring
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    linarith

/-- Reassociate `ValueState ι V (Vec n × Vec n × W₀)` into the two-banknote-register layout
`Vec n × Vec n × (ι × V × W₀)`. -/
noncomputable def reassocClonerState {ι V W₀ : Type*} {n : ℕ}
    [Fintype ι] [Fintype V] [Fintype W₀] :
    ValueState ι V (Vec n × Vec n × W₀) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Vec n × Vec n × (ι × V × W₀)) where
  toFun ψ := WithLp.toLp 2 fun p => ψ.ofLp (p.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.2.2)
  invFun φ := WithLp.toLp 2 fun q => φ.ofLp (q.2.2.1, q.2.2.2.1, q.1, q.2.1, q.2.2.2.2)
  left_inv ψ := by ext ⟨i, v, x, y, w⟩; rfl
  right_inv φ := by ext ⟨x, y, i, v, w⟩; rfl
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : (Vec n × Vec n × (ι × V × W₀)) ≃ (ι × V × (Vec n × Vec n × W₀)) :=
      { toFun := fun p => (p.2.2.1, p.2.2.2.1, p.1, p.2.1, p.2.2.2.2)
        invFun := fun q => (q.2.2.1, q.2.2.2.1, q.1, q.2.1, q.2.2.2.2)
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem reassocClonerState_apply {ι V W₀ : Type*} {n : ℕ}
    [Fintype ι] [Fintype V] [Fintype W₀]
    (ψ : ValueState ι V (Vec n × Vec n × W₀)) (x y : Vec n) (i : ι) (v : V) (w : W₀) :
    (reassocClonerState ψ).ofLp (x, y, i, v, w) = ψ.ofLp (i, v, x, y, w) := by
  simp [reassocClonerState]

theorem reassocClonerState_symm_apply {ι V W₀ : Type*} {n : ℕ}
    [Fintype ι] [Fintype V] [Fintype W₀]
    (φ : EuclideanSpace ℂ (Vec n × Vec n × (ι × V × W₀)))
    (i : ι) (v : V) (x y : Vec n) (w : W₀) :
    (reassocClonerState.symm φ).ofLp (i, v, x, y, w) = φ.ofLp (x, y, i, v, w) := by
  rfl

/-! ### `(C, D)` Superspace Hybrid theorem -/

/-- **Constant-probability query lower bound for subspace state cloning** (Stage 2 of [AC12,
Theorem 25]): for `d ≥ 8`, any `T`-query quantum algorithm (with arbitrary `step`, arbitrary
unitaries `U`, and arbitrary `A`-independent input embedding isometry `E`) achieves average
two-copy cloning probability `p` over uniformly random `d`-subspaces `A ≤ ℤ₂^{2d}` satisfying
`√p ≤ 1 / (2√2) + 32√2 · T · 2^{-d/2}`. -/
theorem ac12_sqrt_prob_le {d : ℕ} (hd : 8 ≤ d) {V W₀ : Type*} [Fintype V] [Fintype W₀]
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Bool × Vec (2 * d)) V (Vec (2 * d) × Vec (2 * d) × W₀) →ₗᵢ[ℂ]
      ValueState (Bool × Vec (2 * d)) V (Vec (2 * d) × Vec (2 * d) × W₀))
    (E : EuclideanSpace ℂ (Vec (2 * d)) →ₗᵢ[ℂ]
      ValueState (Bool × Vec (2 * d)) V (Vec (2 * d) × Vec (2 * d) × W₀))
    (T : ℕ) :
    Real.sqrt ((#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
      ∑ A ∈ subspacesOfDim (2 * d) d,
        twoCopyAcceptProb A
          (reassocClonerState (runValue step U (E (subspaceState A)) (acOracle A) T))) ≤
      1 / (2 * Real.sqrt 2) + 32 * Real.sqrt 2 * (T : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ d) := by
  classical
  set SubD := subspacesOfDim (2 * d) d
  set SubD8 := subspacesOfDim (2 * d) (d + 8)
  set Triples := (SubD ×ˢ (SubD8 ×ˢ SubD8)).filter
    (fun t => t.1 ≤ t.2.1 ∧ orthComplement t.1 ≤ t.2.2)
  set A₀ := stdCoordSubspace (2 * d) d
  have hA₀ : Module.finrank (ZMod 2) A₀ = d := finrank_stdCoordSubspace (by omega)
  set Nsup := #(SubD8.filter (A₀ ≤ ·))
  have hNsup_eq : ∀ A ∈ SubD, #(SubD8.filter (A ≤ ·)) = Nsup ∧
      #(SubD8.filter (orthComplement A ≤ ·)) = Nsup := by
    intro A hA
    have hAdim : Module.finrank (ZMod 2) A = d := mem_subspacesOfDim.mp hA
    have hApdim : Module.finrank (ZMod 2) (orthComplement A) = d := by
      have := finrank_add_finrank_orthComplement A; omega
    exact ⟨card_superspaces_eq hAdim hA₀, card_superspaces_eq hApdim hA₀⟩
  have hNsup_pos : 0 < Nsup := by
    refine Finset.card_pos.mpr ⟨stdCoordSubspace (2 * d) (d + 8),
      mem_filter.mpr ⟨mem_subspacesOfDim.mpr (finrank_stdCoordSubspace (by omega)), ?_⟩⟩
    intro x hx
    rw [mem_stdCoordSubspace_iff]
    intro i hi
    exact mem_stdCoordSubspace_iff.mp hx i (by omega)
  have hSubD_pos : 0 < #SubD := (subspacesOfDim_nonempty (n := 2 * d) (d := d) (by omega)).card_pos
  have hTriples_card : #Triples = #SubD * (Nsup * Nsup) := by
    have hsum : #Triples = ∑ A ∈ SubD,
        #(SubD8.filter (A ≤ ·)) * #(SubD8.filter (orthComplement A ≤ ·)) := by
      rw [← sum_congr rfl (fun A _ => card_product _ _), ← Finset.card_sigma]
      refine Finset.card_bij (fun t _ => ⟨t.1, (t.2.1, t.2.2)⟩) ?_ ?_ ?_
      · intro ⟨A, C, D⟩ ht
        rcases mem_filter.mp ht with ⟨hmem, hAC, hAD⟩
        rcases mem_product.mp hmem with ⟨hA, hCD⟩
        rcases mem_product.mp hCD with ⟨hC, hD⟩
        exact mem_sigma.mpr ⟨hA, mem_product.mpr ⟨mem_filter.mpr ⟨hC, hAC⟩,
          mem_filter.mpr ⟨hD, hAD⟩⟩⟩
      · intro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h
        have h1 := congrArg Sigma.fst h
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        cases h1; cases h2; rfl
      · intro ⟨A, ⟨C, D⟩⟩ hmem
        rcases mem_sigma.mp hmem with ⟨hA, hCD⟩
        rcases mem_product.mp hCD with ⟨hC, hD⟩
        rcases mem_filter.mp hC with ⟨hC8, hAC⟩
        rcases mem_filter.mp hD with ⟨hD8, hAD⟩
        exact ⟨(A, C, D), mem_filter.mpr ⟨mem_product.mpr ⟨hA, mem_product.mpr ⟨hC8, hD8⟩⟩,
          hAC, hAD⟩, rfl⟩
    rw [hsum]
    have hterm : ∀ A ∈ SubD,
        #(SubD8.filter (A ≤ ·)) * #(SubD8.filter (orthComplement A ≤ ·)) = Nsup * Nsup :=
      fun A hA => by rw [(hNsup_eq A hA).1, (hNsup_eq A hA).2]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
  have hTriples_pos : (0 : ℝ) < (#Triples : ℝ) := by
    rw [hTriples_card]; push_cast; positivity
  let ψReal : SubspaceZ2 (2 * d) →
      EuclideanSpace ℂ (Vec (2 * d) × Vec (2 * d) × ((Bool × Vec (2 * d)) × V × W₀)) :=
    fun A => reassocClonerState (runValue step U (E (subspaceState A)) (acOracle A) T)
  let ψHyb : SubspaceZ2 (2 * d) → SubspaceZ2 (2 * d) → SubspaceZ2 (2 * d) →
      EuclideanSpace ℂ (Vec (2 * d) × Vec (2 * d) × ((Bool × Vec (2 * d)) × V × W₀)) :=
    fun A C D => reassocClonerState (runValue step U (E (subspaceState A)) (acOracleCD C D) T)
  set p : ℝ := (#SubD : ℝ)⁻¹ * ∑ A ∈ SubD, twoCopyAcceptProb A (ψReal A)
  have hp_triples : p = (#Triples : ℝ)⁻¹ *
      ∑ t ∈ Triples, ‖twoCopyAcceptOp t.1 (ψReal t.1)‖ ^ 2 := by
    have hsum : ∑ t ∈ Triples, ‖twoCopyAcceptOp t.1 (ψReal t.1)‖ ^ 2 =
        (Nsup * Nsup : ℝ) * ∑ A ∈ SubD, twoCopyAcceptProb A (ψReal A) := by
      have hpart : ∑ t ∈ Triples, ‖twoCopyAcceptOp t.1 (ψReal t.1)‖ ^ 2 =
          ∑ A ∈ SubD, ∑ _CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
            twoCopyAcceptProb A (ψReal A) := by
        rw [← Finset.sum_sigma SubD
          (fun A => (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)))
          (fun p => twoCopyAcceptProb p.1 (ψReal p.1))]
        refine Finset.sum_bij (fun t _ => ⟨t.1, (t.2.1, t.2.2)⟩) ?_ ?_ ?_
          (fun _ _ => (twoCopyAcceptProb_eq_norm_sq _ _).symm)
        · intro ⟨A, C, D⟩ ht
          rcases mem_filter.mp ht with ⟨hmem, hAC, hAD⟩
          rcases mem_product.mp hmem with ⟨hA, hCD⟩
          rcases mem_product.mp hCD with ⟨hC, hD⟩
          exact mem_sigma.mpr ⟨hA, mem_product.mpr ⟨mem_filter.mpr ⟨hC, hAC⟩,
            mem_filter.mpr ⟨hD, hAD⟩⟩⟩
        · intro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h
          have h1 := congrArg Sigma.fst h
          have h2 := eq_of_heq (Sigma.mk.inj h).2
          cases h1; cases h2; rfl
        · intro ⟨A, ⟨C, D⟩⟩ hmem
          rcases mem_sigma.mp hmem with ⟨hA, hCD⟩
          rcases mem_product.mp hCD with ⟨hC, hD⟩
          rcases mem_filter.mp hC with ⟨hC8, hAC⟩
          rcases mem_filter.mp hD with ⟨hD8, hAD⟩
          exact ⟨(A, C, D), mem_filter.mpr ⟨mem_product.mpr ⟨hA, mem_product.mpr ⟨hC8, hD8⟩⟩,
            hAC, hAD⟩, rfl⟩
      rw [hpart, mul_sum]
      refine sum_congr rfl fun A hA => ?_
      rw [sum_const, nsmul_eq_mul, card_product, (hNsup_eq A hA).1, (hNsup_eq A hA).2]
      push_cast; rfl
    rw [hsum, hTriples_card]
    push_cast
    dsimp only [p]
    have hNne : ((Nsup : ℝ) * (Nsup : ℝ)) ≠ 0 := by positivity
    have hSne : (#SubD : ℝ) ≠ 0 := by exact_mod_cast hSubD_pos.ne'
    field_simp [hNne, hSne]
  -- Bound 1: Average hybrid acceptance `≤ 1 / 8`.
  set qHyb : ℝ := (#Triples : ℝ)⁻¹ *
      ∑ t ∈ Triples, ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ ^ 2
  have hqHyb_le : qHyb ≤ 1 / 8 := by
    set ValidCD := (SubD8 ×ˢ SubD8).filter (fun p => orthComplement p.2 ≤ p.1)
    have hpart : ∑ t ∈ Triples, ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ ^ 2 =
        ∑ cd ∈ ValidCD, ∑ A ∈ SubD.filter (fun A => orthComplement cd.2 ≤ A ∧ A ≤ cd.1),
          twoCopyAcceptProb A (ψHyb A cd.1 cd.2) := by
      rw [← Finset.sum_sigma ValidCD
        (fun cd => SubD.filter (fun A => orthComplement cd.2 ≤ A ∧ A ≤ cd.1))
        (fun p => twoCopyAcceptProb p.2 (ψHyb p.2 p.1.1 p.1.2))]
      refine Finset.sum_bij (fun t _ => ⟨(t.2.1, t.2.2), t.1⟩) ?_ ?_ ?_
        (fun _ _ => (twoCopyAcceptProb_eq_norm_sq _ _).symm)
      · intro ⟨A, C, D⟩ ht
        rcases mem_filter.mp ht with ⟨hmem, hAC, hAD⟩
        rcases mem_product.mp hmem with ⟨hA, hCD⟩
        have hDA : orthComplement D ≤ A := by
          have := orthComplement_antitone hAD; rwa [orthComplement_orthComplement] at this
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hCD, hDA.trans hAC⟩,
          mem_filter.mpr ⟨hA, hDA, hAC⟩⟩
      · intro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h
        have h1 := congrArg Sigma.fst h
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        cases h1; cases h2; rfl
      · intro ⟨⟨C, D⟩, A⟩ hmem
        rcases mem_sigma.mp hmem with ⟨hCD, hA⟩
        rcases mem_filter.mp hCD with ⟨hCD8, _⟩
        rcases mem_filter.mp hA with ⟨hAd, hDA, hAC⟩
        have hAD : orthComplement A ≤ D := by
          have := orthComplement_antitone hDA; rwa [orthComplement_orthComplement] at this
        exact ⟨(A, C, D), mem_filter.mpr ⟨mem_product.mpr ⟨hAd, hCD8⟩, hAC, hAD⟩, rfl⟩
    have hcard_part : (#Triples : ℝ) =
        ∑ cd ∈ ValidCD, (#(SubD.filter (fun A => orthComplement cd.2 ≤ A ∧ A ≤ cd.1)) : ℝ) := by
      have h1 : #Triples =
          ∑ cd ∈ ValidCD, #(SubD.filter (fun A => orthComplement cd.2 ≤ A ∧ A ≤ cd.1)) := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun t _ => ⟨(t.2.1, t.2.2), t.1⟩) ?_ ?_ ?_
        · intro ⟨A, C, D⟩ ht
          rcases mem_filter.mp ht with ⟨hmem, hAC, hAD⟩
          rcases mem_product.mp hmem with ⟨hA, hCD⟩
          have hDA : orthComplement D ≤ A := by
            have := orthComplement_antitone hAD; rwa [orthComplement_orthComplement] at this
          exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hCD, hDA.trans hAC⟩,
            mem_filter.mpr ⟨hA, hDA, hAC⟩⟩
        · intro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h
          have h1 := congrArg Sigma.fst h
          have h2 := eq_of_heq (Sigma.mk.inj h).2
          cases h1; cases h2; rfl
        · intro ⟨⟨C, D⟩, A⟩ hmem
          rcases mem_sigma.mp hmem with ⟨hCD, hA⟩
          rcases mem_filter.mp hCD with ⟨hCD8, _⟩
          rcases mem_filter.mp hA with ⟨hAd, hDA, hAC⟩
          have hAD : orthComplement A ≤ D := by
            have := orthComplement_antitone hDA; rwa [orthComplement_orthComplement] at this
          exact ⟨(A, C, D), mem_filter.mpr ⟨mem_product.mpr ⟨hAd, hCD8⟩, hAC, hAD⟩, rfl⟩
      exact_mod_cast h1
    rw [show qHyb = (#Triples : ℝ)⁻¹ * _ from rfl, hpart, inv_mul_le_iff₀ hTriples_pos, hcard_part,
      sum_mul]
    refine sum_le_sum fun ⟨C, D⟩ hCD => ?_
    rcases mem_filter.mp hCD with ⟨hCD8, hDC⟩
    rcases mem_product.mp hCD8 with ⟨hC8, hD8⟩
    let runLin : ℕ → ValueState (Bool × Vec (2 * d)) V (Vec (2 * d) × Vec (2 * d) × W₀) →ₗᵢ[ℂ]
        ValueState (Bool × Vec (2 * d)) V (Vec (2 * d) × Vec (2 * d) × W₀) :=
      Nat.rec (U 0) (fun t prev =>
        (U (t + 1)).comp ((valueOracle step (acOracleCD C D)).toLinearIsometry.comp prev))
    have hrunLin : ∀ t ψ, runLin t ψ = runValue step U ψ (acOracleCD C D) t := by
      intro t ψ; induction t with
      | zero => rfl
      | succ t ih =>
        change U (t + 1) (valueOracle step (acOracleCD C D) (runLin t ψ)) = _
        rw [ih]; rfl
    let VCD : EuclideanSpace ℂ (Vec (2 * d)) →ₗ[ℂ]
        EuclideanSpace ℂ (Vec (2 * d) × Vec (2 * d) × ((Bool × Vec (2 * d)) × V × W₀)) :=
      (reassocClonerState.toLinearIsometry.comp ((runLin T).comp E)).toLinearMap
    have hVCD_norm : ∀ ψ, ‖VCD ψ‖ ≤ ‖ψ‖ := fun ψ => by
      change ‖(reassocClonerState.toLinearIsometry.comp ((runLin T).comp E)) ψ‖ ≤ ‖ψ‖
      rw [LinearIsometry.norm_map]
    have hVCD_eq : ∀ A, VCD (subspaceState A) = ψHyb A C D := fun A => by
      change reassocClonerState (runLin T (E (subspaceState A))) = _
      rw [hrunLin]
    have havg := no_cloning_relative_subspace_avg (d := d) (k := 8) (by omega) hd
      (mem_subspacesOfDim.mp hC8) (mem_subspacesOfDim.mp hD8) hDC VCD hVCD_norm
    simp_rw [hVCD_eq] at havg
    have hconst8 : 32 * (2 : ℝ)⁻¹ ^ 8 = 1 / 8 := by norm_num
    rw [hconst8] at havg
    by_cases hF0 : #(SubD.filter (fun A => orthComplement D ≤ A ∧ A ≤ C)) = 0
    · rw [Finset.card_eq_zero.mp hF0]; simp
    · have hFpos : (0 : ℝ) < (#(SubD.filter (fun A => orthComplement D ≤ A ∧ A ≤ C)) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hF0
      have hmul := (inv_mul_le_iff₀ hFpos).mp havg
      linarith
  -- Bound 2: Average squared distance `𝔼[‖ψReal - ψHyb‖²] ≤ 2048 * T² * 2^{-d}`.
  set qDiff : ℝ := (#Triples : ℝ)⁻¹ *
      ∑ t ∈ Triples, ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖ ^ 2
  have hqDiff_le : qDiff ≤ 2048 * (T : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ d := by
    have hdiff_bound : ∀ t ∈ Triples,
        ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖ ^ 2 ≤
          (T : ℝ) * ∑ s ∈ Finset.range T,
            4 * ∑ q : Bool × Vec (2 * d),
              if acOracle t.1 q ≠ acOracleCD t.2.1 t.2.2 q
              then ‖querySlice q (runValue step U (E (subspaceState t.1)) (acOracle t.1) s)‖ ^ 2
              else 0 := by
      intro ⟨A, C, D⟩ _
      have hnorm_eq : ‖ψReal A - ψHyb A C D‖ =
          ‖runValue step U (E (subspaceState A)) (acOracle A) T -
            runValue step U (E (subspaceState A)) (acOracleCD C D) T‖ := by
        dsimp only [ψReal, ψHyb]
        rw [← map_sub, reassocClonerState.norm_map]
      rw [hnorm_eq]
      have htel := norm_runValue_sub_le step U (E (subspaceState A)) (acOracle A) (acOracleCD C D) T
      have hsq1 := (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)).mpr htel
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range T)
        (f := fun s => ‖valueOracle step (acOracle A)
            (runValue step U (E (subspaceState A)) (acOracle A) s) -
          valueOracle step (acOracleCD C D)
            (runValue step U (E (subspaceState A)) (acOracle A) s)‖)
      rw [card_range] at hcs
      refine (hsq1.trans hcs).trans ?_
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (Nat.cast_nonneg T)
      exact norm_sq_valueOracle_sub_le step (acOracle A) (acOracleCD C D) _
    have havg_oracle : ∀ A ∈ SubD, ∀ q : Bool × Vec (2 * d),
        ((Nsup * Nsup : ℝ)⁻¹ *
          ∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
            if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) ≤
          512 * (2 : ℝ)⁻¹ ^ d := by
      intro A hA ⟨b, x⟩
      have hAdim : Module.finrank (ZMod 2) A = d := mem_subspacesOfDim.mp hA
      have hApdim : Module.finrank (ZMod 2) (orthComplement A) = d := by
        have := finrank_add_finrank_orthComplement A; omega
      have hfrac_le : ((2 : ℝ) ^ 8 - 1) / ((2 : ℝ) ^ d - 1) ≤ 512 * (2 : ℝ)⁻¹ ^ d := by
        have h2d_ge : (2 : ℝ) ^ d / 2 ≤ (2 : ℝ) ^ d - 1 := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ d by omega)
            exact_mod_cast this
          linarith
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := by
          linarith [show (0 : ℝ) < (2 : ℝ) ^ d by positivity]
        rw [div_le_iff₀ hden_pos]
        calc (2 : ℝ) ^ 8 - 1 ≤ 256 := by norm_num
          _ = 512 * (2 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d / 2) := by
              rw [inv_pow]; field_simp [show (2 : ℝ) ^ d ≠ 0 by positivity]; ring
          _ ≤ 512 * (2 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d - 1) :=
              mul_le_mul_of_nonneg_left h2d_ge (by positivity)
      cases b
      · by_cases hxA : x ∈ A
        · have h0 : ∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
              (if acOracle A (false, x) ≠ acOracleCD CD.1 CD.2 (false, x) then (1 : ℝ) else 0) =
                0 := by
            refine sum_eq_zero fun ⟨C, D⟩ hCD => ?_
            have hAC : A ≤ C := (mem_filter.mp (mem_product.mp hCD).1).2
            have h1 : acOracle A (false, x) = true := by
              simp [acOracle, (subspaceOracle_eq_true A x).mpr hxA]
            have h2 : acOracleCD C D (false, x) = true := by
              simp [acOracleCD, (subspaceOracle_eq_true C x).mpr (hAC hxA)]
            simp [h1, h2]
          rw [h0, mul_zero]; positivity
        · rw [sum_product]
          have hinner : ∀ C ∈ SubD8.filter (A ≤ ·),
              ∑ D ∈ SubD8.filter (orthComplement A ≤ ·),
                (if acOracle A (false, x) ≠ acOracleCD C D (false, x) then (1 : ℝ) else 0) =
              (Nsup : ℝ) * (if x ∈ C then (1 : ℝ) else 0) := by
            intro C _
            have heq : ∀ D : SubspaceZ2 (2 * d),
                (if acOracle A (false, x) ≠ acOracleCD C D (false, x) then (1 : ℝ) else 0) =
                if x ∈ C then 1 else 0 := by
              intro D
              have h1 : acOracle A (false, x) = false := by
                simp [acOracle, (subspaceOracle_eq_false A x).mpr hxA]
              by_cases hxC : x ∈ C
              · have h2 : acOracleCD C D (false, x) = true := by
                  simp [acOracleCD, (subspaceOracle_eq_true C x).mpr hxC]
                simp [h1, h2, hxC]
              · have h2 : acOracleCD C D (false, x) = false := by
                  simp [acOracleCD, (subspaceOracle_eq_false C x).mpr hxC]
                simp [h1, h2, hxC]
            simp_rw [heq]
            rw [sum_const, nsmul_eq_mul, (hNsup_eq A hA).2]
          rw [sum_congr rfl hinner, ← mul_sum]
          have hcnt : ∑ C ∈ SubD8.filter (A ≤ ·), (if x ∈ C then (1 : ℝ) else 0) =
              (#(SubD8.filter (fun C => A ≤ C ∧ x ∈ C)) : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext C; simp [and_assoc]
          rw [hcnt]
          have hprob := prob_superspace_contains_vec (d := d) (k := 8) hd hAdim hxA
          rw [(hNsup_eq A hA).1] at hprob
          have hNne : (Nsup : ℝ) ≠ 0 := by exact_mod_cast hNsup_pos.ne'
          calc ((Nsup : ℝ) * (Nsup : ℝ))⁻¹ *
                ((Nsup : ℝ) * (#(SubD8.filter (fun C => A ≤ C ∧ x ∈ C)) : ℝ))
              = (#(SubD8.filter (fun C => A ≤ C ∧ x ∈ C)) : ℝ) / (Nsup : ℝ) := by
                field_simp [hNne]
            _ = ((2 : ℝ) ^ 8 - 1) / ((2 : ℝ) ^ d - 1) := hprob
            _ ≤ 512 * (2 : ℝ)⁻¹ ^ d := hfrac_le
      · by_cases hxAp : x ∈ orthComplement A
        · have h0 : ∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
              (if acOracle A (true, x) ≠ acOracleCD CD.1 CD.2 (true, x) then (1 : ℝ) else 0) =
                0 := by
            refine sum_eq_zero fun ⟨C, D⟩ hCD => ?_
            have hAD : orthComplement A ≤ D := (mem_filter.mp (mem_product.mp hCD).2).2
            have h1 : acOracle A (true, x) = true := by
              simp [acOracle, (subspaceOracle_eq_true (orthComplement A) x).mpr hxAp]
            have h2 : acOracleCD C D (true, x) = true := by
              simp [acOracleCD, (subspaceOracle_eq_true D x).mpr (hAD hxAp)]
            simp [h1, h2]
          rw [h0, mul_zero]; positivity
        · rw [sum_product, Finset.sum_comm]
          have hinner : ∀ D ∈ SubD8.filter (orthComplement A ≤ ·),
              ∑ C ∈ SubD8.filter (A ≤ ·),
                (if acOracle A (true, x) ≠ acOracleCD C D (true, x) then (1 : ℝ) else 0) =
              (Nsup : ℝ) * (if x ∈ D then (1 : ℝ) else 0) := by
            intro D _
            have heq : ∀ C : SubspaceZ2 (2 * d),
                (if acOracle A (true, x) ≠ acOracleCD C D (true, x) then (1 : ℝ) else 0) =
                if x ∈ D then 1 else 0 := by
              intro C
              have h1 : acOracle A (true, x) = false := by
                simp [acOracle, (subspaceOracle_eq_false (orthComplement A) x).mpr hxAp]
              by_cases hxD : x ∈ D
              · have h2 : acOracleCD C D (true, x) = true := by
                  simp [acOracleCD, (subspaceOracle_eq_true D x).mpr hxD]
                simp [h1, h2, hxD]
              · have h2 : acOracleCD C D (true, x) = false := by
                  simp [acOracleCD, (subspaceOracle_eq_false D x).mpr hxD]
                simp [h1, h2, hxD]
            simp_rw [heq]
            rw [sum_const, nsmul_eq_mul, (hNsup_eq A hA).1]
          rw [sum_congr rfl hinner, ← mul_sum]
          have hcnt : ∑ D ∈ SubD8.filter (orthComplement A ≤ ·), (if x ∈ D then (1 : ℝ) else 0) =
              (#(SubD8.filter (fun D => orthComplement A ≤ D ∧ x ∈ D)) : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext D; simp [and_assoc]
          rw [hcnt]
          have hprob := prob_superspace_contains_vec (d := d) (k := 8) hd hApdim hxAp
          rw [(hNsup_eq A hA).2] at hprob
          have hNne : (Nsup : ℝ) ≠ 0 := by exact_mod_cast hNsup_pos.ne'
          calc ((Nsup : ℝ) * (Nsup : ℝ))⁻¹ * ((Nsup : ℝ) *
                  (#(SubD8.filter (fun D => orthComplement A ≤ D ∧ x ∈ D)) : ℝ))
              = (#(SubD8.filter (fun D => orthComplement A ≤ D ∧ x ∈ D)) : ℝ) / (Nsup : ℝ) := by
                field_simp [hNne]
            _ = ((2 : ℝ) ^ 8 - 1) / ((2 : ℝ) ^ d - 1) := hprob
            _ ≤ 512 * (2 : ℝ)⁻¹ ^ d := hfrac_le
    have hsum_le : ∑ t ∈ Triples, ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖ ^ 2 ≤
        ∑ A ∈ SubD, ∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
          (T : ℝ) * ∑ s ∈ Finset.range T,
            4 * ∑ q : Bool × Vec (2 * d),
              (if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) *
                ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2 := by
      refine (sum_le_sum hdiff_bound).trans_eq ?_
      rw [← Finset.sum_sigma SubD
        (fun A => (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)))
        (fun p => (T : ℝ) * ∑ s ∈ Finset.range T, 4 * ∑ q : Bool × Vec (2 * d),
          (if acOracle p.1 q ≠ acOracleCD p.2.1 p.2.2 q then (1 : ℝ) else 0) *
            ‖querySlice q (runValue step U (E (subspaceState p.1)) (acOracle p.1) s)‖ ^ 2)]
      refine Finset.sum_bij (fun t _ => ⟨t.1, (t.2.1, t.2.2)⟩) ?_ ?_ ?_ ?_
      · intro ⟨A, C, D⟩ ht
        rcases mem_filter.mp ht with ⟨hmem, hAC, hAD⟩
        rcases mem_product.mp hmem with ⟨hA, hCD⟩
        rcases mem_product.mp hCD with ⟨hC, hD⟩
        exact mem_sigma.mpr ⟨hA, mem_product.mpr ⟨mem_filter.mpr ⟨hC, hAC⟩,
          mem_filter.mpr ⟨hD, hAD⟩⟩⟩
      · intro ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h
        have h1 := congrArg Sigma.fst h
        have h2 := eq_of_heq (Sigma.mk.inj h).2
        cases h1; cases h2; rfl
      · intro ⟨A, ⟨C, D⟩⟩ hmem
        rcases mem_sigma.mp hmem with ⟨hA, hCD⟩
        rcases mem_product.mp hCD with ⟨hC, hD⟩
        rcases mem_filter.mp hC with ⟨hC8, hAC⟩
        rcases mem_filter.mp hD with ⟨hD8, hAD⟩
        exact ⟨(A, C, D), mem_filter.mpr ⟨mem_product.mpr ⟨hA, mem_product.mpr ⟨hC8, hD8⟩⟩,
          hAC, hAD⟩, rfl⟩
      · intro ⟨A, C, D⟩ _
        congr 1; refine sum_congr rfl fun s _ => ?_
        congr 1; refine sum_congr rfl fun q _ => ?_
        split_ifs <;> simp
    have hperA : ∀ A ∈ SubD,
        ((Nsup * Nsup : ℝ)⁻¹ *
          ∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
            (T : ℝ) * ∑ s ∈ Finset.range T,
              4 * ∑ q : Bool × Vec (2 * d),
                (if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) *
                  ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2) ≤
          2048 * (T : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ d := by
      intro A hA
      rw [← mul_sum, Finset.sum_comm]
      have hswap1 : ∑ s ∈ Finset.range T,
            ∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
              4 * ∑ q : Bool × Vec (2 * d),
                (if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) *
                  ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2 =
          4 * ∑ s ∈ Finset.range T, ∑ q : Bool × Vec (2 * d),
            (∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
              if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) *
              ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [← mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine sum_congr rfl fun q _ => (sum_mul _ _ _).symm
      rw [hswap1]
      have hinner_s : ∀ s ∈ Finset.range T,
          (Nsup * Nsup : ℝ)⁻¹ * ∑ q : Bool × Vec (2 * d),
            (∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
              if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) *
              ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2 ≤
          512 * (2 : ℝ)⁻¹ ^ d := by
        intro s _
        rw [mul_sum]
        have hq_le : ∑ q : Bool × Vec (2 * d),
            (Nsup * Nsup : ℝ)⁻¹ *
              ((∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
                if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) *
                ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2) ≤
            ∑ q : Bool × Vec (2 * d),
              (512 * (2 : ℝ)⁻¹ ^ d) *
                ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2 := by
          refine sum_le_sum fun q _ => ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (havg_oracle A hA q) (sq_nonneg _)
        refine hq_le.trans ?_
        rw [← mul_sum]
        have hsum_qs : ∑ q : Bool × Vec (2 * d),
            ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2 = 1 := by
          have h1 : ∑ q : Bool × Vec (2 * d),
              ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2 =
              ‖runValue step U (E (subspaceState A)) (acOracle A) s‖ ^ 2 := by
            conv_rhs => rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            refine sum_congr rfl fun q _ => EuclideanSpace.norm_sq_eq _
          rw [h1, norm_runValue, E.norm_map, norm_subspaceState, one_pow]
        rw [hsum_qs, mul_one]
      have hstep : (Nsup * Nsup : ℝ)⁻¹ * ((T : ℝ) * (4 * ∑ s ∈ Finset.range T,
          ∑ q : Bool × Vec (2 * d),
            (∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
              if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) *
              ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2)) =
          4 * (T : ℝ) * ∑ s ∈ Finset.range T,
            (Nsup * Nsup : ℝ)⁻¹ * ∑ q : Bool × Vec (2 * d),
              (∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
                if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) *
                ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2 := by
        rw [← mul_sum]; ring
      rw [hstep]
      calc 4 * (T : ℝ) * ∑ s ∈ Finset.range T, _
          ≤ 4 * (T : ℝ) * ∑ _s ∈ Finset.range T, (512 * (2 : ℝ)⁻¹ ^ d) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hinner_s) (by positivity)
        _ = 2048 * (T : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ d := by
            rw [sum_const, card_range, nsmul_eq_mul]; ring
    calc qDiff
        ≤ (#Triples : ℝ)⁻¹ * ∑ A ∈ SubD,
            ∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
              (T : ℝ) * ∑ s ∈ Finset.range T,
                4 * ∑ q : Bool × Vec (2 * d),
                  (if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) *
                    ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (#SubD : ℝ)⁻¹ * ∑ A ∈ SubD, ((Nsup * Nsup : ℝ)⁻¹ *
            ∑ CD ∈ (SubD8.filter (A ≤ ·)) ×ˢ (SubD8.filter (orthComplement A ≤ ·)),
              (T : ℝ) * ∑ s ∈ Finset.range T,
                4 * ∑ q : Bool × Vec (2 * d),
                  (if acOracle A q ≠ acOracleCD CD.1 CD.2 q then (1 : ℝ) else 0) *
                    ‖querySlice q (runValue step U (E (subspaceState A)) (acOracle A) s)‖ ^ 2) := by
          rw [hTriples_card, ← mul_sum]; push_cast; rw [mul_inv, mul_assoc]
      _ ≤ (#SubD : ℝ)⁻¹ * ∑ _A ∈ SubD, (2048 * (T : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ d) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hperA) (by positivity)
      _ = 2048 * (T : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ d := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by exact_mod_cast hSubD_pos.ne'), one_mul]
  -- Combine Bound 1 and Bound 2 via Minkowski / Cauchy-Schwarz on `Triples`.
  have hp_mink : Real.sqrt p ≤ Real.sqrt qHyb + Real.sqrt qDiff := by
    have hpt : ∀ t ∈ Triples,
        ‖twoCopyAcceptOp t.1 (ψReal t.1)‖ ≤
          ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ + ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖ := by
      intro t _
      calc ‖twoCopyAcceptOp t.1 (ψReal t.1)‖
          = ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2) +
              twoCopyAcceptOp t.1 (ψReal t.1 - ψHyb t.1 t.2.1 t.2.2)‖ := by
            rw [← map_add, add_sub_cancel]
        _ ≤ ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ +
              ‖twoCopyAcceptOp t.1 (ψReal t.1 - ψHyb t.1 t.2.1 t.2.2)‖ := norm_add_le _ _
        _ ≤ ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ +
              ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖ :=
            add_le_add_right (norm_twoCopyAcceptOp_le _ _) _
    have hsq_le : p ≤ (Real.sqrt qHyb + Real.sqrt qDiff) ^ 2 := by
      have hqH_nn : 0 ≤ qHyb := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
      have hqD_nn : 0 ≤ qDiff := mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
      have hcs : ((#Triples : ℝ)⁻¹ * ∑ t ∈ Triples,
            ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ *
              ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖) ^ 2 ≤ qHyb * qDiff := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Triples
          (fun t => ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖)
          (fun t => ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖)
        rw [mul_pow]
        calc ((#Triples : ℝ)⁻¹) ^ 2 *
                (∑ t ∈ Triples, ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ *
                  ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖) ^ 2
            ≤ ((#Triples : ℝ)⁻¹) ^ 2 *
                ((∑ t ∈ Triples, ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ ^ 2) *
                  (∑ t ∈ Triples, ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left h (sq_nonneg _)
          _ = qHyb * qDiff := by dsimp only [qHyb, qDiff]; ring
      have hcross : (#Triples : ℝ)⁻¹ * ∑ t ∈ Triples,
            ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ *
              ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖ ≤ Real.sqrt qHyb * Real.sqrt qDiff := by
        rw [← Real.sqrt_mul hqH_nn]
        exact Real.le_sqrt_of_sq_le hcs
      rw [hp_triples]
      calc (#Triples : ℝ)⁻¹ * ∑ t ∈ Triples, ‖twoCopyAcceptOp t.1 (ψReal t.1)‖ ^ 2
          ≤ (#Triples : ℝ)⁻¹ * ∑ t ∈ Triples,
              (‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ +
                ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => ?_) (by positivity)
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hpt t ht)
        _ = qHyb + qDiff + 2 * ((#Triples : ℝ)⁻¹ * ∑ t ∈ Triples,
              ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ *
                ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖) := by
            dsimp only [qHyb, qDiff]
            have hexp : ∑ t ∈ Triples,
                (‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ +
                  ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖) ^ 2 =
                ∑ t ∈ Triples, ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ ^ 2 +
                ∑ t ∈ Triples, ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖ ^ 2 +
                2 * ∑ t ∈ Triples, ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ *
                  ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖ := by
              have h1 : ∀ t ∈ Triples,
                  (‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ +
                    ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖) ^ 2 =
                  ‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ ^ 2 +
                  ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖ ^ 2 +
                  2 * (‖twoCopyAcceptOp t.1 (ψHyb t.1 t.2.1 t.2.2)‖ *
                    ‖ψReal t.1 - ψHyb t.1 t.2.1 t.2.2‖) := fun t _ => by ring
              rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← mul_sum]
            rw [hexp]; ring
        _ ≤ qHyb + qDiff + 2 * (Real.sqrt qHyb * Real.sqrt qDiff) := by linarith
        _ = (Real.sqrt qHyb + Real.sqrt qDiff) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hqH_nn, Real.sq_sqrt hqD_nn]; ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  have h1 : Real.sqrt qHyb ≤ 1 / (2 * Real.sqrt 2) := by
    have h := Real.sqrt_le_sqrt hqHyb_le
    have h8 : Real.sqrt (1 / 8 : ℝ) = 1 / (2 * Real.sqrt 2) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      have : (8 : ℝ) = 4 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rwa [h8] at h
  have h2 : Real.sqrt qDiff ≤ 32 * Real.sqrt 2 * (T : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ d) := by
    have h := Real.sqrt_le_sqrt hqDiff_le
    have h2048 : Real.sqrt (2048 * (T : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ d) =
        32 * Real.sqrt 2 * (T : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ d) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (Nat.cast_nonneg T)]
      have : (2048 : ℝ) = 32 ^ 2 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rwa [h2048] at h
  linarith

/-- **Constant-probability query lower bound**: if a `T`-query algorithm achieves average cloning
probability `p ≥ 1 / 2` over uniformly random `d`-subspaces of `ℤ₂^{2d}` (`d ≥ 8`), then
`2^d ≤ 16384 * T^2` (i.e. `T ≥ 2^{d/2} / 128`). -/
theorem ac12_constant_prob_query_bound {d : ℕ} (hd : 8 ≤ d) {V W₀ : Type*} [Fintype V] [Fintype W₀]
    (step : Bool → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Bool × Vec (2 * d)) V (Vec (2 * d) × Vec (2 * d) × W₀) →ₗᵢ[ℂ]
      ValueState (Bool × Vec (2 * d)) V (Vec (2 * d) × Vec (2 * d) × W₀))
    (E : EuclideanSpace ℂ (Vec (2 * d)) →ₗᵢ[ℂ]
      ValueState (Bool × Vec (2 * d)) V (Vec (2 * d) × Vec (2 * d) × W₀))
    (T : ℕ)
    (hp : (1 / 2 : ℝ) ≤ (#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
      ∑ A ∈ subspacesOfDim (2 * d) d,
        twoCopyAcceptProb A
          (reassocClonerState (runValue step U (E (subspaceState A)) (acOracle A) T))) :
    (2 : ℝ) ^ d ≤ 16384 * (T : ℝ) ^ 2 := by
  have hbound := ac12_sqrt_prob_le hd step U E T
  have hsqrt_half : 1 / Real.sqrt 2 ≤ Real.sqrt ((#(subspacesOfDim (2 * d) d) : ℝ)⁻¹ *
      ∑ A ∈ subspacesOfDim (2 * d) d,
        twoCopyAcceptProb A
          (reassocClonerState (runValue step U (E (subspaceState A)) (acOracle A) T))) := by
    have h := Real.sqrt_le_sqrt hp
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at h
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hstep : 1 / (2 * Real.sqrt 2) ≤ 32 * Real.sqrt 2 * (T : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ d) := by
    have : 1 / Real.sqrt 2 - 1 / (2 * Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by
      field_simp [hsq2_pos.ne']; ring
    linarith
  have h1 : (1 : ℝ) ≤ 128 * (T : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ d) := by
    have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 * Real.sqrt 2 by positivity)
    have hL : 2 * Real.sqrt 2 * (1 / (2 * Real.sqrt 2)) = 1 := by
      field_simp [hsq2_pos.ne']
    have hR : 2 * Real.sqrt 2 * (32 * Real.sqrt 2 * (T : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ d)) =
        128 * (T : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ d) := by
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc 2 * Real.sqrt 2 * (32 * Real.sqrt 2 * (T : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ d))
          = 64 * (Real.sqrt 2 * Real.sqrt 2) * (T : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ d) := by ring
        _ = 128 * (T : ℝ) * Real.sqrt ((2 : ℝ)⁻¹ ^ d) := by rw [hs2]; ring
    linarith
  have hsq := (sq_le_sq₀ zero_le_one (by positivity)).mpr h1
  rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow] at hsq
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hmul := mul_le_mul_of_nonneg_right hsq h2d_pos.le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ h2d_pos.ne', mul_one] at hmul
  norm_num at hmul
  linarith

end Papers.arxiv_2110_09733
