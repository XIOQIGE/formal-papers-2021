module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08262.CornerDefs
public import Papers.arxiv_2111_08262.StrassenLower

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness Characterization, Corner Hypergraph Tightness, and Theorem 8

This module completes the formalization of Section 1.3 (Theorem 8, L545-552) and Section 3.3
(Theorem 35 `\label{thm:tight}`, L1896-1904; Theorem 36 `\label{prop:corner-tight}`, L1909-1924;
and Corollary 37 `\label{cor:cor-tight}`, L1928-1933) of Christandl, Fawzi, Ta, and Zuiddam
(`arXiv:2111.08262v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_08262.asympInducedMatchingNum_eq_of_isTightSet`,
  `Papers.arxiv_2111_08262.asympInducedMatchingNum_adjSupport_eq_of_isTightSet`,
  `Papers.arxiv_2111_08262.asympInducedMatchingNum_eq_card_of_uniform_marginals`:
  full Theorem 35 (`\label{thm:tight}`) equality with compactness attainment and its
  uniform-marginal specialization (L1903-1904).
* `Papers.arxiv_2111_08262.isTightSet_cornerHypergraph_adjSupport`: Theorem 36
  (`\label{prop:corner-tight}`), showing `(cornerHypergraph G).adjSupport` is tight for every
  finite abelian group `G`.
* `Papers.arxiv_2111_08262.asympInducedMatchingNum_cornerHypergraph_eq_sq`: Corollary 37
  (`\label{cor:cor-tight}`), `\tilde{Q}_{\mathrm{IM}}(H_{\cor, G}) = |G|^2`.
* `Papers.arxiv_2111_08262.thm6_cor_tight`: Theorem 8 (L545-552), existence of induced
  matchings `I_1, I_2, I_3 ⊆ G^n × G^n` in `H_{\cor, G}^{\boxtimes n}` of size `|G|^{2n - o(n)}`.

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 1.3 (Theorem 8, L545-552) and Section 3.3
  (L1896-1933); Corollary 37 (`\label{cor:cor-tight}`, L1929) inherits the standing finite abelian
  group hypothesis `[AddCommGroup G] [Fintype G]` from Theorem 36 (`\label{prop:corner-tight}`).
-/

public section

namespace Papers.arxiv_2111_08262

open Filter Topology
open scoped BigOperators

/-! ### Theorem 35 (`\label{thm:tight}`): Full equality and uniform-marginal corollary -/

/-- Theorem 35 (`\label{thm:tight}`, L1896-1902): for every nonempty tight set
`Φ : Set (Fin 3 → V)` (`[Fintype V]`, `[Nonempty V]`), the asymptotic induced matching number
equals the maximum over `P` supported in `Φ` of `\min_{i \in [3]} 2^{H(P_i)}`, and this maximum
is attained. -/
theorem asympInducedMatchingNum_eq_of_isTightSet
    {V : Type*} [Fintype V] [Nonempty V] {Φ : Set (Fin 3 → V)}
    (hΦ : Φ.Nonempty) (htight : IsTightSet Φ) :
    asympInducedMatchingNum Φ =
      sSup {val : ℝ | ∃ P : PMF (Fin 3 → V),
        P.support ⊆ Φ ∧ val = minMarginalEntropyPow (by decide) P} ∧
    ∃ P : PMF (Fin 3 → V), P.support ⊆ Φ ∧
      asympInducedMatchingNum Φ = minMarginalEntropyPow (by decide) P := by
  obtain ⟨P, hP_supp, hP_sSup⟩ := exists_eq_sSup_minMarginalEntropyPow (by decide) hΦ
  have hup := asympInducedMatchingNum_le_max_entropy (by decide) hΦ
  have hlow := minMarginalEntropyPow_le_asympInducedMatchingNum_of_isTightSet htight hP_supp
  have heq : asympInducedMatchingNum Φ =
      sSup {val : ℝ | ∃ Q : PMF (Fin 3 → V),
        Q.support ⊆ Φ ∧ val = minMarginalEntropyPow (by decide) Q} :=
    le_antisymm hup (hP_sSup ▸ hlow)
  exact ⟨heq, P, hP_supp, heq.trans hP_sSup.symm⟩

/-- Hypergraph form of Theorem 35 (`\label{thm:tight}`, L1896-1902): for any directed `3`-uniform
hypergraph `H` on a finite nonempty vertex type whose adjacency support `H.adjSupport` is tight,
`\tilde{Q}_{\mathrm{IM}}(\Phi_H) = \max_{P \in \mathcal{P}(\Phi_H)} \min_{i \in [3]} 2^{H(P_i)}`.
-/
theorem asympInducedMatchingNum_adjSupport_eq_of_isTightSet
    {V : Type*} [Fintype V] [Nonempty V] (H : DirectedHypergraph 3 V)
    (htight : IsTightSet H.adjSupport) :
    asympInducedMatchingNum H.adjSupport =
      sSup {val : ℝ | ∃ P : PMF (Fin 3 → V),
        P.support ⊆ H.adjSupport ∧ val = minMarginalEntropyPow (by decide) P} ∧
    ∃ P : PMF (Fin 3 → V), P.support ⊆ H.adjSupport ∧
      asympInducedMatchingNum H.adjSupport = minMarginalEntropyPow (by decide) P :=
  asympInducedMatchingNum_eq_of_isTightSet
    ⟨fun _ ↦ Classical.arbitrary V,
      (DirectedHypergraph.mem_adjSupport_iff).mpr (Or.inr ⟨Classical.arbitrary V, rfl⟩)⟩
    htight

/-- Uniform-marginal specialization of Theorem 35 (L1903-1904): if `H.adjSupport` is tight and
admits a distribution `P` supported in `H.adjSupport` whose three coordinate marginals are uniform
on `V`, then `\tilde{Q}_{\mathrm{IM}}(\Phi_H) = |V|`. -/
theorem asympInducedMatchingNum_eq_card_of_uniform_marginals
    {V : Type*} [Fintype V] [Nonempty V] {Φ : Set (Fin 3 → V)}
    (htight : IsTightSet Φ) {P : PMF (Fin 3 → V)} (hP_supp : P.support ⊆ Φ)
    (hP_unif : ∀ i : Fin 3,
      P.map (fun e ↦ e i) = uniformFinsetPMF (Finset.univ : Finset V) Finset.univ_nonempty) :
    asympInducedMatchingNum Φ = (Fintype.card V : ℝ) := by
  refine le_antisymm (asympInducedMatchingNum_le_card (by decide) Φ) ?_
  have hmin_eq : minMarginalEntropyPow (by decide) P = (Fintype.card V : ℝ) := by
    refine le_antisymm (minMarginalEntropyPow_le_card (by decide) P) ?_
    refine le_minMarginalEntropyPow (by decide) fun i ↦ ?_
    rw [hP_unif i, pmfEntropyBase_uniform_finset Finset.univ Finset.univ_nonempty,
      Finset.card_univ, Real.rpow_logb (by norm_num) (by norm_num)
        (Nat.cast_pos.mpr Fintype.card_pos)]
  exact hmin_eq ▸ minMarginalEntropyPow_le_asympInducedMatchingNum_of_isTightSet htight hP_supp

/-! ### Theorem 36 (`\label{prop:corner-tight}`): Tightness of the corner hypergraph -/

private lemma mem_cornerHypergraph_adjSupport_iff_exists {G : Type*} [AddCommGroup G]
    {e : Fin 3 → G × G} :
    e ∈ (cornerHypergraph G).adjSupport ↔
      ∃ x y d : G, e = ![(x, y), (x + d, y), (x, y + d)] := by
  rw [DirectedHypergraph.mem_adjSupport_iff, mem_cornerHypergraph_edges_iff]
  constructor
  · rintro (⟨x, y, d, _, h⟩ | ⟨⟨x, y⟩, h⟩)
    · exact ⟨x, y, d, h⟩
    · refine ⟨x, y, 0, ?_⟩
      ext i : 1; fin_cases i <;> simp [congr_fun h _]
  · rintro ⟨x, y, d, rfl⟩
    by_cases hd : d = 0
    · refine Or.inr ⟨(x, y), ?_⟩
      ext i : 1; fin_cases i <;> simp [hd]
    · exact Or.inl ⟨x, y, d, hd, rfl⟩

/-- Theorem 36 (`\label{prop:corner-tight}`, L1909-1924): for every finite abelian group `G`, the
adjacency-tensor support `(cornerHypergraph G).adjSupport` is tight. -/
theorem isTightSet_cornerHypergraph_adjSupport
    (G : Type*) [AddCommGroup G] [Finite G] :
    IsTightSet (cornerHypergraph G).adjSupport := by
  cases nonempty_fintype G
  let m : ℕ := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos (α := G)
  let φ : G ≃ Fin m := Fintype.equivFin G
  let u0 : G × G → ℤ := fun p ↦ (φ p.1 : ℤ) + (m : ℤ) * (φ p.2 : ℤ)
  let u1 : G × G → ℤ := fun p ↦ (m : ℤ) ^ 2 * (φ (p.1 + p.2) : ℤ) - (m : ℤ) * (φ p.2 : ℤ)
  let u2 : G × G → ℤ := fun p ↦ -(m : ℤ) ^ 2 * (φ (p.1 + p.2) : ℤ) - (φ p.1 : ℤ)
  let u : Fin 3 → G × G → ℤ := ![u0, u1, u2]
  have hφ_bdd : ∀ g : G, 0 ≤ (φ g : ℤ) ∧ (φ g : ℤ) < (m : ℤ) := fun g ↦
    ⟨Nat.cast_nonneg _, by exact_mod_cast (φ g).isLt⟩
  have hu0_inj : Function.Injective u0 := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
    have ha1 := hφ_bdd a₁; have ha2 := hφ_bdd a₂
    have hb1 := hφ_bdd b₁; have hb2 := hφ_bdd b₂
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_pos
    have h2 : (φ a₂ : ℤ) = (φ b₂ : ℤ) := by
      dsimp only [u0] at heq
      nlinarith
    have h1 : (φ a₁ : ℤ) = (φ b₁ : ℤ) := by
      dsimp only [u0] at heq
      rw [h2] at heq; linarith
    have e1 : a₁ = b₁ := φ.injective (Fin.ext (by exact_mod_cast h1))
    have e2 : a₂ = b₂ := φ.injective (Fin.ext (by exact_mod_cast h2))
    exact Prod.ext e1 e2
  have hu1_inj : Function.Injective u1 := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
    have ha2 := hφ_bdd a₂; have hb2 := hφ_bdd b₂
    have hm_ne : (m : ℤ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    have heq' : (m : ℤ) * ((m : ℤ) * (φ (a₁ + a₂) : ℤ) - (φ a₂ : ℤ)) =
        (m : ℤ) * ((m : ℤ) * (φ (b₁ + b₂) : ℤ) - (φ b₂ : ℤ)) := by
      dsimp only [u1] at heq
      linear_combination heq
    have hdiv := mul_left_cancel₀ hm_ne heq'
    have h12 : (φ (a₁ + a₂) : ℤ) = (φ (b₁ + b₂) : ℤ) := by nlinarith
    have h2 : (φ a₂ : ℤ) = (φ b₂ : ℤ) := by
      rw [h12] at hdiv; linarith
    have e2 : a₂ = b₂ := φ.injective (Fin.ext (by exact_mod_cast h2))
    have es : a₁ + a₂ = b₁ + b₂ := φ.injective (Fin.ext (by exact_mod_cast h12))
    have e1 : a₁ = b₁ := add_right_cancel (e2 ▸ es)
    exact Prod.ext e1 e2
  have hu2_inj : Function.Injective u2 := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
    have ha1 := hφ_bdd a₁; have hb1 := hφ_bdd b₁
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_pos
    have heq' : (m : ℤ) ^ 2 * (φ (a₁ + a₂) : ℤ) + (φ a₁ : ℤ) =
        (m : ℤ) ^ 2 * (φ (b₁ + b₂) : ℤ) + (φ b₁ : ℤ) := by
      dsimp only [u2] at heq
      linear_combination -heq
    have h12 : (φ (a₁ + a₂) : ℤ) = (φ (b₁ + b₂) : ℤ) := by
      have hm2 : (φ a₁ : ℤ) < (m : ℤ) ^ 2 := by nlinarith
      have hm2' : (φ b₁ : ℤ) < (m : ℤ) ^ 2 := by nlinarith
      nlinarith
    have h1 : (φ a₁ : ℤ) = (φ b₁ : ℤ) := by
      rw [h12] at heq'; linarith
    have e1 : a₁ = b₁ := φ.injective (Fin.ext (by exact_mod_cast h1))
    have es : a₁ + a₂ = b₁ + b₂ := φ.injective (Fin.ext (by exact_mod_cast h12))
    have e2 : a₂ = b₂ := add_left_cancel (e1 ▸ es)
    exact Prod.ext e1 e2
  rw [isTightSet_iff]
  refine ⟨u, fun i ↦ by fin_cases i <;> assumption, fun a ha ↦ ?_⟩
  obtain ⟨g₁, g₂, d, rfl⟩ := mem_cornerHypergraph_adjSupport_iff_exists.mp ha
  rw [Fin.sum_univ_three]
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, u0, u1, u2]
  have hcomm : g₁ + d + g₂ = g₁ + (g₂ + d) := by abel
  rw [hcomm]
  ring

/-! ### Corollary 37 (`\label{cor:cor-tight}`) and Theorem 8 -/

private def cornerParamToTuple {G : Type*} [AddCommGroup G] (t : G × G × G) : Fin 3 → G × G :=
  ![(t.1, t.2.1), (t.1 + t.2.2, t.2.1), (t.1, t.2.1 + t.2.2)]

private lemma cornerParamToTuple_coord_equiv {G : Type*} [AddCommGroup G] (i : Fin 3) :
    Function.Bijective (fun t : G × G × G ↦ (cornerParamToTuple t i, t.2.2)) := by
  fin_cases i
  · refine ⟨fun a b h ↦ ?_, fun ⟨⟨x, y⟩, d⟩ ↦ ⟨(x, y, d), rfl⟩⟩
    have h0 := Prod.ext_iff.mp (Prod.ext_iff.mp h).1
    exact Prod.ext h0.1 (Prod.ext h0.2 (Prod.ext_iff.mp h).2)
  · refine ⟨fun a b h ↦ ?_, fun ⟨⟨x, y⟩, d⟩ ↦ ⟨(x - d, y, d), ?_⟩⟩
    · have h0 := Prod.ext_iff.mp (Prod.ext_iff.mp h).1
      have h01 : a.1 + a.2.2 = b.1 + b.2.2 := h0.1
      have h02 : a.2.1 = b.2.1 := h0.2
      have hd : a.2.2 = b.2.2 := (Prod.ext_iff.mp h).2
      have h1 : a.1 = b.1 := add_right_cancel (hd ▸ h01)
      exact Prod.ext h1 (Prod.ext h02 hd)
    · simp [cornerParamToTuple]
  · refine ⟨fun a b h ↦ ?_, fun ⟨⟨x, y⟩, d⟩ ↦ ⟨(x, y - d, d), ?_⟩⟩
    · have h0 := Prod.ext_iff.mp (Prod.ext_iff.mp h).1
      have h01 : a.1 = b.1 := h0.1
      have h02 : a.2.1 + a.2.2 = b.2.1 + b.2.2 := h0.2
      have hd : a.2.2 = b.2.2 := (Prod.ext_iff.mp h).2
      have h2 : a.2.1 = b.2.1 := add_right_cancel (hd ▸ h02)
      exact Prod.ext h01 (Prod.ext h2 hd)
    · simp [cornerParamToTuple]

/-- Corollary 37 (`\label{cor:cor-tight}`, L1928-1933): for every finite abelian group `G`,
`\tilde{Q}_{\mathrm{IM}}(H_{\cor, G}) = |G|^2`. -/
theorem asympInducedMatchingNum_cornerHypergraph_eq_sq
    (G : Type*) [AddCommGroup G] [Fintype G] :
    asympInducedMatchingNum (cornerHypergraph G).adjSupport = (Fintype.card G : ℝ) ^ 2 := by
  classical
  let Q : PMF (G × G × G) :=
    uniformFinsetPMF (Finset.univ : Finset (G × G × G)) Finset.univ_nonempty
  let P : PMF (Fin 3 → G × G) := Q.map cornerParamToTuple
  have hP_supp : P.support ⊆ (cornerHypergraph G).adjSupport := by
    intro e he
    rw [PMF.support_map] at he
    obtain ⟨⟨g₁, g₂, d⟩, _, rfl⟩ := he
    exact mem_cornerHypergraph_adjSupport_iff_exists.mpr ⟨g₁, g₂, d, rfl⟩
  have hP_unif : ∀ i : Fin 3,
      P.map (fun e ↦ e i) =
        uniformFinsetPMF (Finset.univ : Finset (G × G)) Finset.univ_nonempty := by
    intro i
    ext p
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
      uniformFinsetPMF_apply_of_mem Finset.univ_nonempty (Finset.mem_univ p)]
    dsimp only [Function.comp_apply]
    have hcard_fib : (Finset.univ.filter fun t : G × G × G ↦ p = cornerParamToTuple t i).card =
        Fintype.card G := by
      refine Finset.card_bij (fun t _ ↦ t.2.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro t₁ ht₁ t₂ ht₂ hd
        have heq₁ := (Finset.mem_filter.mp ht₁).2
        have heq₂ := (Finset.mem_filter.mp ht₂).2
        exact (cornerParamToTuple_coord_equiv i).1 (Prod.ext (heq₁.symm.trans heq₂) hd)
      · intro d _
        obtain ⟨t, ht⟩ := (cornerParamToTuple_coord_equiv i).2 (p, d)
        have ht1 := congr_arg Prod.fst ht
        have ht2 := congr_arg Prod.snd ht
        dsimp only at ht1 ht2
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1.symm⟩, ht2⟩
    have hsum : (∑ t : G × G × G, if p = cornerParamToTuple t i then Q t else 0) =
        (Fintype.card G : ENNReal) * (Fintype.card (G × G × G) : ENNReal)⁻¹ := by
      rw [← Finset.sum_filter (p := fun t : G × G × G ↦ p = cornerParamToTuple t i),
        Finset.sum_congr rfl fun t _ ↦
          uniformFinsetPMF_apply_of_mem Finset.univ_nonempty (Finset.mem_univ t),
        Finset.sum_const, hcard_fib, Finset.card_univ, nsmul_eq_mul]
    trans (Fintype.card G : ENNReal) * (Fintype.card (G × G × G) : ENNReal)⁻¹
    · convert hsum
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        Nat.cast_mul, Nat.cast_mul, mul_comm (Fintype.card G : ENNReal)
          ((Fintype.card G : ENNReal) * (Fintype.card G : ENNReal)),
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
        ← mul_assoc, mul_right_comm,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _),
        one_mul]
  have hres := asympInducedMatchingNum_eq_card_of_uniform_marginals
    (isTightSet_cornerHypergraph_adjSupport G) hP_supp hP_unif
  simpa [Fintype.card_prod, sq] using hres

/-- Theorem 8 (L545-552): for every finite abelian group `G`, `H_{\cor, G}^{\boxtimes n}` has an
induced matching of size `s(n) = |G|^{2n - o(n)}`; explicitly, for every `n ≥ 1`, there exist
injective lists `I₁, I₂, I₃ : Fin (s n) → (Fin n → G) × (Fin n → G)` with
`s(n) = |G|^{2n - ε(n)}`, `ε(n) / n → 0`, and `(I₁ α, I₂ β, I₃ γ)` forming a corner
`(∃ x y d, I₁ α = (x, y) ∧ I₂ β = (x + d, y) ∧ I₃ γ = (x, y + d))` iff `α = β = γ`. -/
theorem thm6_cor_tight (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ s : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n →
        s n = inducedMatchingNum ((cornerHypergraph G).strongPow n).adjSupport ∧
        ∃ I₁ I₂ I₃ : Fin (s n) → (Fin n → G) × (Fin n → G),
          Function.Injective I₁ ∧ Function.Injective I₂ ∧ Function.Injective I₃ ∧
          ∀ α β γ : Fin (s n),
            (∃ x y d : Fin n → G,
              I₁ α = (x, y) ∧ I₂ β = (x + d, y) ∧ I₃ γ = (x, y + d)) ↔ α = β ∧ β = γ) ∧
      Tendsto (fun n : ℕ ↦ (s n : ℝ) ^ (1 / (n : ℝ))) atTop
        (𝓝 ((Fintype.card G : ℝ) ^ 2)) ∧
      ∃ ε : ℕ → ℝ, Tendsto (fun n : ℕ ↦ ε n / (n : ℝ)) atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n →
          (Fintype.card G : ℝ) ^ (2 * (n : ℝ) - ε n) = (s n : ℝ) ∧
          (s n : ℝ) ≤ (Fintype.card G : ℝ) ^ (2 * n) := by
  let s : ℕ → ℕ := fun n ↦ inducedMatchingNum ((cornerHypergraph G).strongPow n).adjSupport
  have hpi : ∀ n : ℕ, inducedMatchingNum (cornerHypergraph (Fin n → G)).adjSupport = s n :=
    fun n ↦ (cornerHypergraphPiIso G n).inducedMatchingNum_eq
  have h_sup : ∀ n : ℕ, s n = inducedMatchingNum (supportPow (cornerHypergraph G).adjSupport n) :=
    fun n ↦ by rw [supportPow_adjSupport_eq (by decide) (cornerHypergraph G) n]
  have hlists : ∀ n : ℕ, 1 ≤ n →
      ∃ I₁ I₂ I₃ : Fin (s n) → (Fin n → G) × (Fin n → G),
        Function.Injective I₁ ∧ Function.Injective I₂ ∧ Function.Injective I₃ ∧
        ∀ α β γ : Fin (s n),
          (∃ x y d : Fin n → G,
            I₁ α = (x, y) ∧ I₂ β = (x + d, y) ∧ I₃ γ = (x, y + d)) ↔ α = β ∧ β = γ := by
    intro n _
    have hs_le : s n ≤ inducedMatchingNum (cornerHypergraph (Fin n → G)).adjSupport :=
      (hpi n).symm.le
    obtain ⟨I, hI, hmem⟩ := (le_inducedMatchingNum_iff_lists (by decide)).mp hs_le
    refine ⟨I 0, I 1, I 2, hI 0, hI 1, hI 2, fun α β γ ↦ ?_⟩
    have hiff := hmem ![α, β, γ]
    have hfun : (fun i : Fin 3 ↦ I i (![α, β, γ] i)) = ![I 0 α, I 1 β, I 2 γ] := by
      ext i : 1; fin_cases i <;> rfl
    rw [hfun, mem_cornerHypergraph_adjSupport_iff_exists] at hiff
    constructor
    · rintro ⟨x, y, d, h1, h2, h3⟩
      have hex : ∃ t : Fin (s n), ∀ i : Fin 3, ![α, β, γ] i = t :=
        hiff.mp ⟨x, y, d, by ext i : 1; fin_cases i <;> simp [h1, h2, h3]⟩
      obtain ⟨t, ht⟩ := hex
      exact ⟨(ht 0).trans (ht 1).symm, (ht 1).trans (ht 2).symm⟩
    · rintro ⟨rfl, rfl⟩
      have hex : ∃ x y d : Fin n → G,
          ![I 0 α, I 1 α, I 2 α] = ![(x, y), (x + d, y), (x, y + d)] :=
        hiff.mpr ⟨α, fun i ↦ by fin_cases i <;> rfl⟩
      obtain ⟨x, y, d, heq⟩ := hex
      exact ⟨x, y, d, congr_fun heq 0, congr_fun heq 1, congr_fun heq 2⟩
  have htend : Tendsto (fun n : ℕ ↦ (s n : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 ((Fintype.card G : ℝ) ^ 2)) := by
    have hlim :=
      tendsto_inducedMatchingNum_supportPow_rpow (by decide) (cornerHypergraph G).adjSupport
    rw [asympInducedMatchingNum_cornerHypergraph_eq_sq G] at hlim
    simpa [h_sup] using hlim
  have hs_pos : ∀ n : ℕ, 1 ≤ s n := fun n ↦ by
    have h1 : 1 ≤ ((cornerHypergraph G).strongPow n).indepNum := by
      rw [← cornerFreeNumber_pi_eq_indepNum_strongPow]
      exact (one_le_cornerFreeNumber_and_le_card_sq (Fin n → G)).1
    exact h1.trans (indepNum_le_inducedMatchingNum (by decide) _)
  have hs_le_pow : ∀ n : ℕ, (s n : ℝ) ≤ (Fintype.card G : ℝ) ^ (2 * n) := fun n ↦ by
    have hnat : s n ≤ Fintype.card (Fin n → G × G) :=
      inducedMatchingNum_le_card (by decide) _
    have hcard : Fintype.card (Fin n → G × G) = Fintype.card G ^ (2 * n) := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul, mul_comm]
    exact_mod_cast hnat.trans_eq hcard
  refine ⟨s, fun n hn ↦ ⟨rfl, hlists n hn⟩, htend, ?_⟩
  by_cases hG1 : Fintype.card G ≤ 1
  · have hG_eq1 : Fintype.card G = 1 := by
      have := Fintype.card_pos (α := G); omega
    refine ⟨fun _ ↦ 0, by simp, fun n _ ↦ ?_⟩
    have hsn1 : s n = 1 := by
      have hs1 := hs_pos n
      have hs_ub : (s n : ℝ) ≤ 1 := by simpa [hG_eq1] using hs_le_pow n
      have hs_ub_nat : s n ≤ 1 := by exact_mod_cast hs_ub
      omega
    simp [hG_eq1, hsn1]
  · have hG_gt1 : 1 < Fintype.card G := by omega
    have hG_gt1_r : (1 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hG_gt1
    have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
    let ε : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) - Real.logb (Fintype.card G : ℝ) (s n : ℝ)
    have ht_pos : 0 < (Fintype.card G : ℝ) ^ 2 := by positivity
    have hlogb_tend :
        Tendsto (fun n : ℕ ↦ Real.logb (Fintype.card G : ℝ) ((s n : ℝ) ^ (1 / (n : ℝ))))
          atTop (𝓝 (Real.logb (Fintype.card G : ℝ) ((Fintype.card G : ℝ) ^ 2))) := by
      have hlog_c : ContinuousAt Real.log ((Fintype.card G : ℝ) ^ 2) :=
        Real.continuousAt_log ht_pos.ne'
      have hlog_t := hlog_c.tendsto.comp htend
      have hdiv := hlog_t.div_const (Real.log (Fintype.card G : ℝ))
      simpa [Real.logb] using hdiv
    have hlogb_val : Real.logb (Fintype.card G : ℝ) ((Fintype.card G : ℝ) ^ 2) = 2 := by
      rw [← Real.rpow_natCast, Real.logb_rpow hG_pos hG_gt1_r.ne', Nat.cast_ofNat]
    rw [hlogb_val] at hlogb_tend
    have heps_tend : Tendsto (fun n : ℕ ↦ ε n / (n : ℝ)) atTop (𝓝 0) := by
      have hsub := tendsto_const_nhds (x := (2 : ℝ)) |>.sub hlogb_tend
      rw [sub_self] at hsub
      refine hsub.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hs_pos_r : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr (hs_pos n)
      dsimp only [ε]
      rw [Real.logb, Real.logb, Real.log_rpow hs_pos_r, one_div_mul_eq_div, div_div,
        mul_comm (n : ℝ) _, ← div_div]
      field_simp [hn_pos.ne']
    refine ⟨ε, heps_tend, fun n _ ↦ ⟨?_, hs_le_pow n⟩⟩
    have hs_pos_r : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr (hs_pos n)
    have hexp : 2 * (n : ℝ) - ε n = Real.logb (Fintype.card G : ℝ) (s n : ℝ) := by
      dsimp only [ε]; ring
    rw [hexp, Real.rpow_logb hG_pos hG_gt1_r.ne' hs_pos_r]

end Papers.arxiv_2111_08262
