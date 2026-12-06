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

import Papers.arxiv_2107_05886.ApproxColoring
import Papers.arxiv_2107_05886.Consistency
import Papers.arxiv_2107_05886.MainTheorem
import Papers.arxiv_2107_05886.Probabilistic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Graph Coloring Width Lower Bound

Formalizes Theorem 6 Part 2 (`thm:genericbounds`) of Albert Atserias and Víctor Dalmau, *Promise
Constraint Satisfaction and Width* (`arXiv:2107.05886`, `main.tex:1984–1999, 2135–2215`):

* For every `ε ∈ (0, 1/2)`, `q(n) = Θ(n^ε)` with `q(n) ≥ 3`, `γ < 1 - 3ε`, and `k(n) = O(n^γ)`,
  there exist arbitrarily large finite graphs `G` on `n` vertices such that `G ≤_{k(n)} K_3` and
  `G ↛ K_{q(n)}`.
-/

public section

namespace Papers.arxiv_2107_05886

/-! ### Theorem 6 (`thm:genericbounds`), Part 2: Sublinear Width Lower Bound `Ω(n^{1 - 3ε})` -/

/-- Symmetrizing an injective-tuple `2`-ary structure `I` produces a `SimpleGraph (Fin n)` that
preserves `k`-consistency with `K_3` and reflects homomorphisms to `K_q`. -/
private def symmetrizeHypergraph {n : ℕ} (H : HypergraphState n 2) : SimpleGraph (Fin n) where
  Adj u v := ∃ t ∈ (hypergraphStruct H).rel (), (t 0 = u ∧ t 1 = v) ∨ (t 0 = v ∧ t 1 = u)
  symm.symm := fun _ _ ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩
  loopless.irrefl := fun u ⟨t, ht, h⟩ ↦ by
    rcases ht with ⟨e, _, ht⟩
    subst ht
    have hinj := edgeOrderTuple_injective e
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact absurd (hinj (h0.trans h1.symm)) (by decide)
    · exact absurd (hinj (h0.trans h1.symm)) (by decide)

private theorem symmetrizeHypergraph_kConsistent {n k p : ℕ} (H : HypergraphState n 2)
    (hcons : KConsistent (hypergraphStruct H) (completeGraphStruct p) k) :
    KConsistent (RelStructure.ofSimpleGraph (symmetrizeHypergraph H))
      (completeGraphStruct p) k := by
  rcases hcons with ⟨S, hS⟩
  refine ⟨S, hS.nonempty, ?_, hS.restrict_mem, hS.extend_mem⟩
  intro h hh ⟨⟩ e s he hes
  rw [mem_completeGraphStruct_rel]
  rcases he with ⟨t, ht, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · have hrel := hS.isPartialHom h hh () t s ht fun i ↦ by
      fin_cases i
      · simpa [h0] using hes 0
      · simpa [h1] using hes 1
    rwa [mem_completeGraphStruct_rel] at hrel
  · have hrel := hS.isPartialHom h hh () t ![s 1, s 0] ht fun i ↦ by
      fin_cases i
      · simpa [h0] using hes 1
      · simpa [h1] using hes 0
    rw [mem_completeGraphStruct_rel] at hrel
    exact hrel.symm

private theorem symmetrizeHypergraph_not_hasHom {n q : ℕ} (H : HypergraphState n 2)
    (hno : ¬ HasHom (hypergraphStruct H) (completeGraphStruct q)) :
    ¬ HasHom (RelStructure.ofSimpleGraph (symmetrizeHypergraph H)) (completeGraphStruct q) := by
  rintro ⟨f⟩
  apply hno
  refine ⟨⟨f.toFun, fun ⟨⟩ t ht ↦ ?_⟩⟩
  exact f.map_rel () t ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩

private theorem half_le_log_two_aux : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-((1 : ℝ) / 2)) := by
    linarith [Real.add_one_le_exp (-((1 : ℝ) / 2))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hpos := Real.exp_pos ((1 : ℝ) / 2)
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  calc
    (1 : ℝ) / 2 = Real.log (Real.exp ((1 : ℝ) / 2)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

/-- **Theorem 6, Part 2 (`thm:genericbounds`, `main.tex:1984–1999, 2135–2215`)**: Fix
`ε ∈ (0, 1/2)`, `q(n) = Θ(n^ε)` with `q(n) ≥ 3` for `n ≥ 1`, `γ < 1 - 3ε`, and `k(n) = O(n^γ)`.
Then there exist arbitrarily large finite graphs `G` on `n` vertices such that `G ≤_{k(n)} K_3`
and `G ↛ K_{q(n)}`. -/
theorem approxColoring_width_lower_bound {ε γ : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hγ : γ < 1 - 3 * ε)
    (q k : ℕ → ℕ) (hq3 : ∀ n, 1 ≤ n → 3 ≤ q n)
    (hq_theta : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N_q : ℕ,
      ∀ n ≥ N_q, c₁ * (n : ℝ) ^ ε ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ c₂ * (n : ℝ) ^ ε)
    (hk_O : ∃ C_k : ℝ, 0 < C_k ∧ ∃ N_k : ℕ, ∀ n ≥ N_k, (k n : ℝ) ≤ C_k * (n : ℝ) ^ γ) :
    ∀ N₀ : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n ∧
      KConsistent (RelStructure.ofSimpleGraph G) (completeGraphStruct 3) (k n) ∧
      ¬ HasHom (RelStructure.ofSimpleGraph G) (completeGraphStruct (q n)) := by
  rcases hq_theta with ⟨c₁, c₂, hc₁, hc₂, N_q, hNq⟩
  rcases hk_O with ⟨C_k, hCk, N_k, hNk⟩
  intro N₀
  by_cases hγ_neg : γ < 0
  · -- When `γ < 0`, `k(n) = 0` for large `n`, and a clique `K_{q(n)+1}` in `Fin n` works.
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C_k ^ (-(1 / γ)))
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((2 * c₂) ^ (1 / (1 - ε)))
    let n : ℕ := max (max N₀ (max N_q N_k)) (max (max N₂ N₃) 2)
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hkn0 : k n = 0 := by
      have hN₂n : N₂ ≤ n := by omega
      have hgt : C_k ^ (-(1 / γ)) < (n : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN₂n)
      have hpos_exp : 0 < -γ := by linarith
      have hpow := Real.rpow_lt_rpow (by positivity) hgt hpos_exp
      rw [← Real.rpow_mul hCk.le, show -(1 / γ) * -γ = 1 by field_simp [hγ_neg.ne],
        Real.rpow_one] at hpow
      have hkn_le : (k n : ℝ) ≤ C_k * (n : ℝ) ^ γ := hNk n (by omega)
      have hlt1 : C_k * (n : ℝ) ^ γ < 1 := by
        rw [show γ = -(-γ) by ring, Real.rpow_neg hnpos.le]
        have hpos_r := Real.rpow_pos_of_pos hnpos (-γ)
        have : C_k * ((n : ℝ) ^ (-γ))⁻¹ = C_k / (n : ℝ) ^ (-γ) := by rw [div_eq_mul_inv]
        rw [this, div_lt_one hpos_r]
        exact hpow
      have hlt1' : (k n : ℝ) < 1 := lt_of_le_of_lt hkn_le hlt1
      have hkn_lt : k n < 1 := by exact_mod_cast hlt1'
      omega
    have hqn_lt : q n < n := by
      have hqle : (q n : ℝ) ≤ c₂ * (n : ℝ) ^ ε := (hNq n (by omega)).2
      have hN₃n : N₃ ≤ n := by omega
      have hgt : (2 * c₂) ^ (1 / (1 - ε)) < (n : ℝ) := lt_of_lt_of_le hN₃ (by exact_mod_cast hN₃n)
      have h1ε : 0 < 1 - ε := by linarith
      have hpow := Real.rpow_lt_rpow (by positivity) hgt h1ε
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1ε.ne', Real.rpow_one] at hpow
      have hsplit : (n : ℝ) = (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) := by
        rw [← Real.rpow_add hnpos, add_sub_cancel, Real.rpow_one]
      have hlt : c₂ * (n : ℝ) ^ ε < (n : ℝ) := by
        have hposε : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hnpos ε
        nlinarith
      exact_mod_cast (lt_of_le_of_lt hqle hlt)
    let G : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ u ≠ v ∧ u.1 ≤ q n ∧ v.1 ≤ q n
        symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
        loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩ }
    refine ⟨n, G, by omega, ?_, ?_⟩
    · rw [hkn0]
      refine ⟨{fun _ ↦ none}, ⟨fun _ ↦ none, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ rfl ⟨⟩ _ _ _ hts; cases hts 0
      · rintro _ rfl X; exact restrictPartial_none X
      · intro _ _ hlt; omega
    · rintro ⟨f⟩
      let emb : Fin (q n + 1) → Fin n := fun i ↦ ⟨i.1, by omega⟩
      have hinj : Function.Injective (f.toFun ∘ emb) := by
        intro i j hij
        by_contra hne
        have hadj : G.Adj (emb i) (emb j) :=
          ⟨fun h ↦ hne (Fin.ext (congrArg (fun x : Fin n ↦ x.1) h)),
            Nat.lt_succ_iff.mp i.2, Nat.lt_succ_iff.mp j.2⟩
        have hrel := f.map_rel () ![emb i, emb j] hadj
        rw [mem_completeGraphStruct_rel] at hrel
        exact hrel hij
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle
      omega
  · -- Main regime `0 ≤ γ < 1 - 3ε` (so `ε < 1/3`): Section 4.5 digraph construction.
    push Not at hγ_neg
    have hε3 : 3 * ε < 1 := by linarith
    have hden0 : 0 < 1 - ε - γ := by linarith
    let δ₀ : ℝ := ε / (1 - ε - γ)
    have hδ₀pos : 0 < δ₀ := div_pos hε0 hden0
    have hδ₀half : δ₀ < 1 / 2 := by
      dsimp only [δ₀]
      rw [div_lt_iff₀ hden0]
      linarith
    let δ : ℝ := (δ₀ + 1 / 2) / 2
    have hδ0 : 0 < δ := by dsimp only [δ]; linarith
    have hδ_gt : δ₀ < δ := by dsimp only [δ]; linarith
    have hδ_half : δ < 1 / 2 := by dsimp only [δ]; linarith
    let β : ℝ := 1 + δ
    have hβpos : 0 < β := by linarith
    let δ' : ℝ := (1 - 2 * δ) / (6 * (1 + δ))
    have hδ'pos : 0 < δ' := div_pos (by linarith) (by linarith)
    let C : ℝ := (1 + δ) * (4 : ℝ) ^ (δ / (1 + δ)) * Real.exp ((-4 - 3 * δ) / (1 + δ))
    have hCpos : 0 < C := by positivity
    -- Exponent gap `τ = (1 - (1 + δ) ε / δ) - γ > 0` from `δ₀ < δ`.
    have hγ_lt : γ < 1 - (1 + δ) * ε / δ := by
      have h1 : ε < δ * (1 - ε - γ) := by
        have := (div_lt_iff₀ hden0).mp hδ_gt
        linarith
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
      rw [div_lt_iff₀ hδ0]
      nlinarith
    let τ : ℝ := 1 - (1 + δ) * ε / δ - γ
    have hτpos : 0 < τ := sub_pos.mpr hγ_lt
    -- Choose tiny `η > 0` to absorb `log(q(n))` inside `d(n) = 5 q(n) log(q(n))`.
    let η : ℝ := min (τ * δ / (2 * (1 + δ))) ((1 - 2 * ε) / 4)
    have hηpos : 0 < η := lt_min (by positivity) (by linarith)
    let dFn (n : ℕ) : ℝ := 5 * (q n : ℝ) * Real.log (q n : ℝ)
    let αFn (n : ℕ) : ℝ := (C / dFn n) ^ ((1 + δ) / δ)
    let cFn (n : ℕ) : ℝ := 3 * (k n : ℝ) / δ'
    -- Bound `dFn n ≤ B_d * n^{ε + ε * η}` for all `n ≥ max N_q 1`.
    let B_d : ℝ := 5 * c₂ ^ (1 + η) / η
    have hBd_pos : 0 < B_d := by positivity
    have hd_upper : ∀ n ≥ max N_q 1, dFn n ≤ B_d * (n : ℝ) ^ (ε + ε * η) := fun n hn ↦ by
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hqpos : (0 : ℝ) < (q n : ℝ) := by
        exact_mod_cast (show 1 ≤ q n by have := hq3 n hn1; omega)
      have hqle : (q n : ℝ) ≤ c₂ * (n : ℝ) ^ ε := (hNq n (le_trans (le_max_left _ _) hn)).2
      have hlog : Real.log (q n : ℝ) ≤ (q n : ℝ) ^ η / η := log_le_rpow_div hqpos hηpos
      have hqpow : (q n : ℝ) * (q n : ℝ) ^ η = (q n : ℝ) ^ (1 + η) := by
        rw [Real.rpow_add hqpos, Real.rpow_one]
      have hqpow_le : (q n : ℝ) ^ (1 + η) ≤ c₂ ^ (1 + η) * (n : ℝ) ^ (ε + ε * η) := by
        calc
          (q n : ℝ) ^ (1 + η) ≤ (c₂ * (n : ℝ) ^ ε) ^ (1 + η) :=
            Real.rpow_le_rpow hqpos.le hqle (by positivity)
          _ = c₂ ^ (1 + η) * ((n : ℝ) ^ ε) ^ (1 + η) :=
            Real.mul_rpow hc₂.le (by positivity)
          _ = c₂ ^ (1 + η) * (n : ℝ) ^ (ε + ε * η) := by
            rw [← Real.rpow_mul hnpos.le]
            congr 2; ring
      dsimp only [dFn, B_d]
      calc
        5 * (q n : ℝ) * Real.log (q n : ℝ)
            ≤ 5 * (q n : ℝ) * ((q n : ℝ) ^ η / η) := by gcongr
        _ = 5 / η * ((q n : ℝ) * (q n : ℝ) ^ η) := by ring
        _ = 5 / η * (q n : ℝ) ^ (1 + η) := by rw [hqpow]
        _ ≤ 5 / η * (c₂ ^ (1 + η) * (n : ℝ) ^ (ε + ε * η)) := by gcongr
        _ = 5 * c₂ ^ (1 + η) / η * (n : ℝ) ^ (ε + ε * η) := by ring
    -- Lower bound `dFn n ≥ (5/2) * c₁ * n^ε` for `n ≥ max N_q 1`.
    have hd_lower : ∀ n ≥ max N_q 1, (5 / 2) * c₁ * (n : ℝ) ^ ε ≤ dFn n := fun n hn ↦ by
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hq3n : 3 ≤ q n := hq3 n hn1
      have hlogq : (1 : ℝ) / 2 ≤ Real.log (q n : ℝ) :=
        half_le_log_two_aux.trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ q n by omega)))
      have hqge : c₁ * (n : ℝ) ^ ε ≤ (q n : ℝ) := (hNq n (le_trans (le_max_left _ _) hn)).1
      dsimp only [dFn]
      have h1 : (5 / 2) * c₁ * (n : ℝ) ^ ε = 5 * (c₁ * (n : ℝ) ^ ε) * (1 / 2) := by ring
      rw [h1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hqge (by norm_num)) hlogq
        (by norm_num) (by positivity)
    -- Pick a single large `n` satisfying C3, C5, C6 simultaneously.
    have hex_n : ∃ n : ℕ, max (max N₀ (max N_q N_k)) 4 ≤ n ∧
        αFn n ≤ (β / dFn n) * ((2 : ℝ) / Real.exp 1) ^ (2 : ℝ) ∧
        cFn n / (αFn n * β) ≤ (n : ℝ) ∧
        1 ≤ dFn n ∧ dFn n ≤ (n : ℝ) := by
      let T1 : ℝ := (C ^ ((1 + δ) / δ) / (β * ((2 : ℝ) / Real.exp 1) ^ (2 : ℝ))) ^ δ
      obtain ⟨M1, hM1⟩ := exists_nat_gt ((T1 / ((5 / 2) * c₁)) ^ (1 / ε))
      have hgap6 : 0 < 1 - (ε + ε * η) := by
        have hηle : η ≤ (1 - 2 * ε) / 4 := min_le_right _ _
        nlinarith
      obtain ⟨M2, hM2⟩ := exists_nat_gt (B_d ^ (1 / (1 - (ε + ε * η))))
      let τ' : ℝ := 1 - ((1 + δ) / δ) * (ε + ε * η) - γ
      have hτ'pos : 0 < τ' := by
        have hηle : η ≤ τ * δ / (2 * (1 + δ)) := min_le_left _ _
        have hprod : ((1 + δ) / δ) * (ε * η) ≤ τ / 2 := by
          have h1 : ((1 + δ) / δ) * η ≤ τ / 2 := by
            have hmul := mul_le_mul_of_nonneg_left hηle (by positivity : (0 : ℝ) ≤ (1 + δ) / δ)
            have heq : (1 + δ) / δ * (τ * δ / (2 * (1 + δ))) = τ / 2 := by
              field_simp [hδ0.ne', hβpos.ne']
            linarith
          have hε1 : ε ≤ 1 := by linarith
          calc
            ((1 + δ) / δ) * (ε * η) = ε * (((1 + δ) / δ) * η) := by ring
            _ ≤ 1 * (τ / 2) := mul_le_mul hε1 h1 (by positivity) zero_le_one
            _ = τ / 2 := one_mul _
        have heq : τ' = τ - ((1 + δ) / δ) * (ε * η) := by dsimp only [τ', τ]; ring
        linarith
      let K5 : ℝ := 3 * C_k / (δ' * β) * (B_d / C) ^ ((1 + δ) / δ)
      obtain ⟨M3, hM3⟩ := exists_nat_gt (K5 ^ (1 / τ'))
      let n : ℕ := max (max (max N₀ (max N_q N_k)) 4) (max M1 (max M2 M3))
      have hnBase : max (max N₀ (max N_q N_k)) 4 ≤ n := le_max_left _ _
      have hnNq1 : max N_q 1 ≤ n := by omega
      have hn1 : 1 ≤ n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hd_ge1 : 1 ≤ dFn n := by
        have hq3n : 3 ≤ q n := hq3 n hn1
        have hlog3 : (1 : ℝ) / 2 ≤ Real.log (q n : ℝ) :=
          half_le_log_two_aux.trans
            (Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ q n by omega)))
        have hqR : (3 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hq3n
        dsimp only [dFn]
        nlinarith
      have hdpos : 0 < dFn n := lt_of_lt_of_le zero_lt_one hd_ge1
      refine ⟨n, hnBase, ?_, ?_, hd_ge1, ?_⟩
      · -- C3: `(C / d)^{(1+δ)/δ} ≤ (β / d) * (2 / e)^2`.
        have hM1n : M1 ≤ n := by omega
        have hM1le : (T1 / ((5 / 2) * c₁)) ^ (1 / ε) < (n : ℝ) :=
          lt_of_lt_of_le hM1 (by exact_mod_cast hM1n)
        have hT1_le_d : T1 ≤ dFn n := by
          have hpow := Real.rpow_lt_rpow (by positivity) hM1le hε0
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε0.ne', Real.rpow_one] at hpow
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 5 / 2 * c₁)).mp hpow
          have h2 := hd_lower n hnNq1
          linarith
        have hd_invδ : C ^ ((1 + δ) / δ) / (β * ((2 : ℝ) / Real.exp 1) ^ (2 : ℝ)) ≤
            (dFn n) ^ (1 / δ) := by
          have hpow := Real.rpow_le_rpow (by positivity) hT1_le_d (by positivity : (0 : ℝ) ≤ 1 / δ)
          dsimp only [T1] at hpow
          rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hδ0.ne', Real.rpow_one] at hpow
        have hd_split : (dFn n) ^ ((1 + δ) / δ) = dFn n * (dFn n) ^ (1 / δ) := by
          rw [show (1 + δ) / δ = 1 + 1 / δ by field_simp [hδ0.ne']; ring,
            Real.rpow_add hdpos, Real.rpow_one]
        dsimp only [αFn]
        rw [Real.div_rpow hCpos.le hdpos.le, hd_split]
        have hmul :=
          (div_le_iff₀ (by positivity : 0 < β * ((2 : ℝ) / Real.exp 1) ^ (2 : ℝ))).mp hd_invδ
        rw [div_le_iff₀ (mul_pos hdpos (Real.rpow_pos_of_pos hdpos _))]
        calc
          C ^ ((1 + δ) / δ)
              ≤ (dFn n) ^ (1 / δ) * (β * ((2 : ℝ) / Real.exp 1) ^ (2 : ℝ)) := hmul
          _ = β / dFn n * ((2 : ℝ) / Real.exp 1) ^ (2 : ℝ) *
                (dFn n * (dFn n) ^ (1 / δ)) := by
                field_simp [hdpos.ne']
      · -- C5: `cFn n / (αFn n * β) ≤ n`.
        have hM3n : M3 ≤ n := by omega
        have hM3le : K5 ^ (1 / τ') < (n : ℝ) := lt_of_lt_of_le hM3 (by exact_mod_cast hM3n)
        have hK5_le : K5 ≤ (n : ℝ) ^ τ' := by
          have hpow := Real.rpow_lt_rpow (by positivity) hM3le hτ'pos
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ'pos.ne', Real.rpow_one] at hpow
          exact hpow.le
        have hkn_le : (k n : ℝ) ≤ C_k * (n : ℝ) ^ γ := hNk n (by omega)
        have hd_le := hd_upper n hnNq1
        have hα_inv : (αFn n)⁻¹ ≤
            (B_d / C) ^ ((1 + δ) / δ) * (n : ℝ) ^ (((1 + δ) / δ) * (ε + ε * η)) := by
          dsimp only [αFn]
          rw [← Real.inv_rpow (by positivity), inv_div]
          calc
            (dFn n / C) ^ ((1 + δ) / δ)
                ≤ (B_d * (n : ℝ) ^ (ε + ε * η) / C) ^ ((1 + δ) / δ) :=
                  Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hd_le hCpos.le)
                    (by positivity)
            _ = ((B_d / C) * (n : ℝ) ^ (ε + ε * η)) ^ ((1 + δ) / δ) := by
                  congr 1; ring
            _ = (B_d / C) ^ ((1 + δ) / δ) * ((n : ℝ) ^ (ε + ε * η)) ^ ((1 + δ) / δ) :=
                  Real.mul_rpow (by positivity) (by positivity)
            _ = (B_d / C) ^ ((1 + δ) / δ) * (n : ℝ) ^ (((1 + δ) / δ) * (ε + ε * η)) := by
                  rw [← Real.rpow_mul hnpos.le, mul_comm (ε + ε * η)]
        have hαpos : 0 < αFn n := by dsimp only [αFn]; positivity
        calc
          cFn n / (αFn n * β)
              = 3 * (k n : ℝ) / (δ' * β) * (αFn n)⁻¹ := by
                dsimp only [cFn]; field_simp [hδ'pos.ne', hαpos.ne', hβpos.ne']
          _ ≤ 3 * (C_k * (n : ℝ) ^ γ) / (δ' * β) *
                ((B_d / C) ^ ((1 + δ) / δ) * (n : ℝ) ^ (((1 + δ) / δ) * (ε + ε * η))) := by
                gcongr
          _ = K5 * ((n : ℝ) ^ γ * (n : ℝ) ^ (((1 + δ) / δ) * (ε + ε * η))) := by
                dsimp only [K5]; ring
          _ ≤ (n : ℝ) ^ τ' * ((n : ℝ) ^ γ * (n : ℝ) ^ (((1 + δ) / δ) * (ε + ε * η))) := by
                gcongr
          _ = (n : ℝ) := by
                rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
                have hexp : τ' + (γ + (1 + δ) / δ * (ε + ε * η)) = 1 := by
                  dsimp only [τ']; ring
                rw [hexp, Real.rpow_one]
      · -- C6 upper bound `dFn n ≤ n`.
        have hM2n : M2 ≤ n := by omega
        have hM2le : B_d ^ (1 / (1 - (ε + ε * η))) < (n : ℝ) :=
          lt_of_lt_of_le hM2 (by exact_mod_cast hM2n)
        have hBd_le : B_d ≤ (n : ℝ) ^ (1 - (ε + ε * η)) := by
          have hpow := Real.rpow_lt_rpow (by positivity) hM2le hgap6
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap6.ne', Real.rpow_one] at hpow
          exact hpow.le
        calc
          dFn n ≤ B_d * (n : ℝ) ^ (ε + ε * η) := hd_upper n hnNq1
          _ ≤ (n : ℝ) ^ (1 - (ε + ε * η)) * (n : ℝ) ^ (ε + ε * η) := by gcongr
          _ = (n : ℝ) := by rw [← Real.rpow_add hnpos, sub_add_cancel, Real.rpow_one]
    rcases hex_n with ⟨n, hnBase, hC3_raw, hC5, hd1, hdn_raw⟩
    have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hnBase
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hq3n : 3 ≤ q n := hq3 n hn1
    have hq2n : 2 ≤ q n := by omega
    have hqpos : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast (show 1 ≤ q n by omega)
    have hdpos : 0 < dFn n := lt_of_lt_of_le zero_lt_one hd1
    have hαpos : 0 < αFn n := by dsimp only [αFn]; positivity
    -- Check C7: `p1 2 (dFn n) n (q n) < 1/2` and `p2 2 (dFn n) n (αFn n) β < 1/3`.
    have hp1_lt : p1 2 (dFn n) n (q n) < 1 / 2 := by
      have hp1_eq : p1 2 (dFn n) n (q n) = ((q n : ℝ) ^ (-(1 / 4 : ℝ))) ^ n := by
        rw [p1_eq_pow]
        dsimp only [dFn]
        congr 1
        simp only [Nat.cast_ofNat]
        have harg : -(5 * (q n : ℝ) * Real.log (q n : ℝ)) /
            ((2 : ℝ) ^ 2 * (q n : ℝ) ^ (2 - 1)) =
            -(5 / 4 : ℝ) * Real.log (q n : ℝ) := by
          field_simp [hqpos.ne']; ring
        rw [harg, show -(5 / 4 : ℝ) * Real.log (q n : ℝ) = Real.log ((q n : ℝ) ^ (-(5 / 4 : ℝ))) by
              rw [Real.log_rpow hqpos],
          Real.exp_log (Real.rpow_pos_of_pos hqpos _)]
        calc
          (q n : ℝ) * (q n : ℝ) ^ (-(5 / 4 : ℝ))
              = (q n : ℝ) ^ (1 : ℝ) * (q n : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [Real.rpow_one]
          _ = (q n : ℝ) ^ (1 + -(5 / 4 : ℝ)) := (Real.rpow_add hqpos _ _).symm
          _ = (q n : ℝ) ^ (-(1 / 4 : ℝ)) := by congr 1; ring
      rw [hp1_eq]
      have hbase_le : (q n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hqpos.le, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hq3n) (by norm_num))
      calc
        ((q n : ℝ) ^ (-(1 / 4 : ℝ))) ^ n
            ≤ ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hbase_le n
        _ ≤ ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 := by
              have hlt1 : (3 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
                rw [Real.rpow_neg (by norm_num)]
                exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
              exact pow_le_pow_of_le_one (by positivity) hlt1 hn4
        _ = 1 / 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num
        _ < 1 / 2 := by norm_num
    have hp2_lt : p2 2 (dFn n) n (αFn n) β < 1 / 3 := by
      have hterm : ∀ v ∈ Finset.Icc 1 ⌊αFn n * (n : ℝ)⌋₊,
          p2Term 2 (dFn n) n β v ≤ ((1 : ℝ) / 4) ^ v := by
        intro v hv
        have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
        have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
        have hvn : (v : ℝ) / (n : ℝ) ≤ αFn n :=
          (div_le_iff₀ hnpos).mpr ((Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hv).2)
        have hbase_le : ((n : ℝ) / (v : ℝ)) ^ (1 - ((2 - 1 : ℕ) : ℝ) * β) * (dFn n) ^ β *
            Real.exp (1 + ((2 + 1 : ℕ) : ℝ) * β) * (2 : ℝ) ^ (-(2 : ℝ) * β) * β ^ (-β) ≤
            1 / 4 := by
          have hexp1 : (1 : ℝ) - ((2 - 1 : ℕ) : ℝ) * β = -δ := by dsimp only [β]; norm_num
          rw [hexp1, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          have hvn_δ : ((v : ℝ) / (n : ℝ)) ^ δ ≤ (αFn n) ^ δ :=
            Real.rpow_le_rpow (by positivity) hvn hδ0.le
          have hαδ : (αFn n) ^ δ = C ^ β / (dFn n) ^ β := by
            dsimp only [αFn, β]
            rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hδ0.ne',
              Real.div_rpow hCpos.le hdpos.le]
          have hCβ : C ^ β = β ^ β * (4 : ℝ) ^ δ * Real.exp (-4 - 3 * δ) := by
            dsimp only [C, β]
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hβpos.ne',
              ← Real.exp_mul, div_mul_cancel₀ _ hβpos.ne']
          have h2pow : (2 : ℝ) ^ (-(2 : ℝ) * β) = (4 : ℝ) ^ (-β) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          calc
            ((v : ℝ) / (n : ℝ)) ^ δ * (dFn n) ^ β * Real.exp (1 + ((2 + 1 : ℕ) : ℝ) * β) *
                (2 : ℝ) ^ (-(2 : ℝ) * β) * β ^ (-β)
                ≤ (αFn n) ^ δ * (dFn n) ^ β * Real.exp (1 + ((2 + 1 : ℕ) : ℝ) * β) *
                  (2 : ℝ) ^ (-(2 : ℝ) * β) * β ^ (-β) := by gcongr
            _ = 1 / 4 := by
                rw [hαδ, hCβ, h2pow]
                have hexp_cancel :
                    Real.exp (-4 - 3 * δ) * Real.exp (1 + ((2 + 1 : ℕ) : ℝ) * β) = 1 := by
                  rw [← Real.exp_add]
                  have : -4 - 3 * δ + (1 + ((2 + 1 : ℕ) : ℝ) * β) = 0 := by
                    dsimp only [β]; push_cast; ring
                  rw [this, Real.exp_zero]
                have hβ_cancel : β ^ β * β ^ (-β) = 1 := by
                  rw [← Real.rpow_add hβpos, add_neg_cancel, Real.rpow_zero]
                have h4_cancel : (4 : ℝ) ^ δ * (4 : ℝ) ^ (-β) = 1 / 4 := by
                  rw [← Real.rpow_add (by norm_num)]
                  have : δ + -β = -1 := by dsimp only [β]; ring
                  rw [this, Real.rpow_neg_one, one_div]
                have hd_ne : (dFn n) ^ β ≠ 0 := (Real.rpow_pos_of_pos hdpos β).ne'
                calc
                  β ^ β * (4 : ℝ) ^ δ * Real.exp (-4 - 3 * δ) / (dFn n) ^ β * (dFn n) ^ β *
                      Real.exp (1 + ((2 + 1 : ℕ) : ℝ) * β) * (4 : ℝ) ^ (-β) * β ^ (-β)
                      = (β ^ β * β ^ (-β)) * ((4 : ℝ) ^ δ * (4 : ℝ) ^ (-β)) *
                        (Real.exp (-4 - 3 * δ) * Real.exp (1 + ((2 + 1 : ℕ) : ℝ) * β)) *
                        ((dFn n) ^ β / (dFn n) ^ β) := by ring
                  _ = 1 * (1 / 4) * 1 * 1 := by
                        rw [hβ_cancel, h4_cancel, hexp_cancel, div_self hd_ne]
                  _ = 1 / 4 := by ring
        exact pow_le_pow_left₀ (by positivity) hbase_le v
      exact (Finset.sum_le_sum hterm).trans_lt (sum_quarter_pow_lt_one_third ⌊αFn n * (n : ℝ)⌋₊)
    have hC7 :
        p1 2 (dFn n) n (Fintype.card (Fin (q n))) + p2 2 (dFn n) n (αFn n) β < 1 := by
      rw [Fintype.card_fin]; linarith
    have hC3 : αFn n ≤ (β / dFn n) ^ (1 / ((2 - 1 : ℕ) : ℝ)) *
        ((2 : ℝ) / Real.exp 1) ^ ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ)) := by
      simpa using hC3_raw
    have hC2 : β ≤ (1 + δ) / ((2 - 1 : ℕ) : ℝ) := by simp [β]
    have hdn : dFn n ≤ (n : ℝ) ^ (2 - 1) := by simpa using hdn_raw
    obtain ⟨H, hnoHom, hsparse, _⟩ :=
      exists_sparse_nonhomomorphic (completeGraphStruct (q n))
        (not_isReflexive_completeGraph (q n)) le_rfl (by simpa using hq2n) hn1 hδ0 hβpos hC2
        hαpos hC3 hC5 hd1 hdn hC7
    have hconsI : KConsistent (hypergraphStruct H) (completeGraphStruct 3) (k n) :=
      kConsistent_of_sparse_digraph (completeGraph_satisfies_A1 le_rfl) hδ0 hδ_half hβpos le_rfl
        hαpos (le_of_eq (by dsimp only [cFn, δ']; simp only [Fintype.card_fin]; ring)) hC5 hsparse
    exact ⟨n, symmetrizeHypergraph H,
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnBase),
      symmetrizeHypergraph_kConsistent H hconsI,
      symmetrizeHypergraph_not_hasHom H hnoHom⟩

end Papers.arxiv_2107_05886
