module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian van Daalen, Inigo Bermejo, Lianne
   Ippel, Andre Dekker, "Privacy preserving n-party scalar product protocol", arXiv:2112.09436,
   https://arxiv.org/abs/2112.09436, DOI: https://doi.org/10.1109/TPDS.2023.3238768. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09436.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Correctness of the $2$-Party, $3$-Party, and $n$-Party Scalar Product Protocols

Proves all algebraic identities, recursive correctness theorems, worked examples, and
pseudocode/appendix discrepancy counterexamples in Sections 2.1–2.5, Section 3.2, and
Appendices A–B of van Daalen, Ippel, Dekker, and Bermejo,
*Privacy Preserving $n$-Party Scalar Product Protocol* (`arXiv:2112.09436`, `main.tex`).

## Main results

* `Papers.arxiv_2112_09436.duZhan_step4_eq`, `Papers.arxiv_2112_09436.duZhan_correct`:
  exact correctness of the $2$-party Du–Zhan protocol (Section 2.1, `main.tex:191–200`).
* `Papers.arxiv_2112_09436.threePartyNaive_expansion`: exact residual expansion for the
  naïve $3$-party translation (Section 2.2, `main.tex:218`; Appendix A, `main.tex:479–504`).
* `Papers.arxiv_2112_09436.appendixA_last_line_discrepancy`: counterexample showing the
  transcription slip in the final line of Appendix A (`main.tex:502–503`).
* `Papers.arxiv_2112_09436.threeParty_u3_eq`, `Papers.arxiv_2112_09436.threeParty_correct`,
  `Papers.arxiv_2112_09436.threeParty_leftover_as_twoParty`: exact correctness of the
  corrected $3$-party protocol (Sections 2.3–2.4, `main.tex:225–245`).
* `Papers.arxiv_2112_09436.nParty_accum_eq`, `Papers.arxiv_2112_09436.naivePartyAccum_eq`:
  master closed-form expansion for general $n \ge 1$ showing the exact leftover weights
  `-(|S| - 1)` for `2 ≤ |S| < n` and the `-(n - 2) * φ(∏ R_i)` residual of the naïve
  unscaled share sum (Section 2.3, `main.tex:226`; Section 2.5, `main.tex:260–266`).
* `Papers.arxiv_2112_09436.fourParty_leftover_decomposition`: explicit split of the
  $4$-party leftovers into $6$ weight-$1$ terms ($2$ random factors) and $4$ weight-$2$ terms
  ($3$ random factors), matching Section 3.2 (`main.tex:343`).
* `Papers.arxiv_2112_09436.nPartyEval_correct`: end-to-end recursive correctness of
  `nPartyEval` for all $n \ge 2$ over any commutative ring, plus non-degenerate witness
  `Papers.arxiv_2112_09436.nPartyEval_nondegenerate_witness`.
* `Papers.arxiv_2112_09436.algorithm1_sign_counterexample_three`,
  `Papers.arxiv_2112_09436.algorithm1_unweighted_counterexample_four`,
  `Papers.arxiv_2112_09436.algorithm1_selection_counterexample_three`: concrete
  counterexamples documenting the sign, multiplicity, and subset-selection discrepancies in
  Algorithm 1 (`main.tex:270–313`).
* `Papers.arxiv_2112_09436.appendixB_u1_eq` through
  `Papers.arxiv_2112_09436.appendixB_final_eq`: full numerical verification of every
  intermediate step in Appendix B (`main.tex:506–744`).
-/

public section

namespace Papers.arxiv_2112_09436

/-! ### Section 2.1: Original $2$-party Du–Zhan protocol -/

/-- Step 4 of the $2$-party Du–Zhan protocol (`main.tex:197`):
whenever $r_a + r_b = R_a \cdot R_b$, Alice's scalar $v_1$ equals $A \cdot B - v_2$. -/
theorem duZhan_step4_eq {ι R : Type*} [Fintype ι] [CommRing R]
    (A B Ra Rb : ι → R) (ra rb v₂ : R) (hshare : ra + rb = dotProduct Ra Rb) :
    duZhanStep4 A B Ra Rb ra rb v₂ = dotProduct A B - v₂ := by
  rw [duZhanStep4_eq_step3, duZhanStep3_eq, add_dotProduct, dotProduct_add, ← hshare]
  ring

/-- Step 5 of the $2$-party Du–Zhan protocol (`main.tex:198`):
whenever $r_a + r_b = R_a \cdot R_b$, Bob recovers $v_1 + v_2 = A \cdot B$. -/
theorem duZhan_correct {ι R : Type*} [Fintype ι] [CommRing R]
    (A B Ra Rb : ι → R) (ra rb v₂ : R) (hshare : ra + rb = dotProduct Ra Rb) :
    duZhanOutput A B Ra Rb ra rb v₂ = dotProduct A B := by
  rw [duZhanOutput_eq_step4, duZhan_step4_eq A B Ra Rb ra rb v₂ hshare, sub_add_cancel]

/-! ### Sections 2.2–2.4 & Appendix A: $3$-party protocols -/

/-- Coordinatewise identity underlying the $3$-party algebraic expansion (Appendix A,
`main.tex:484–504`). -/
private theorem threeParty_coord_identity {R : Type*} [CommRing R]
    (a b c ra rb rc : R) :
    (a + ra) * (c + rc) * b - ra * (b + rb) * (c + rc) - rc * (a + ra) * (b + rb) =
      a * b * c - a * rb * rc - b * ra * rc - c * ra * rb - 2 * (ra * rb * rc) := by
  ring

/-- Helper rewriting the trace of a triple product of diagonal sums into a coordinatewise sum. -/
private theorem trace_three_diag_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) :
    Matrix.trace
        ((Matrix.diagonal A + Matrix.diagonal Ra) *
          (Matrix.diagonal C + Matrix.diagonal Rc) * Matrix.diagonal B) -
      Matrix.trace
        (Matrix.diagonal Ra * (Matrix.diagonal B + Matrix.diagonal Rb) *
          (Matrix.diagonal C + Matrix.diagonal Rc)) -
      Matrix.trace
        (Matrix.diagonal Rc * (Matrix.diagonal A + Matrix.diagonal Ra) *
          (Matrix.diagonal B + Matrix.diagonal Rb)) =
      Matrix.trace (Matrix.diagonal A * Matrix.diagonal B * Matrix.diagonal C) -
        Matrix.trace (Matrix.diagonal A * Matrix.diagonal Rb * Matrix.diagonal Rc) -
        Matrix.trace (Matrix.diagonal B * Matrix.diagonal Ra * Matrix.diagonal Rc) -
        Matrix.trace (Matrix.diagonal C * Matrix.diagonal Ra * Matrix.diagonal Rb) -
        2 * Matrix.trace (Matrix.diagonal Ra * Matrix.diagonal Rb * Matrix.diagonal Rc) := by
  have hA : Matrix.diagonal A + Matrix.diagonal Ra = Matrix.diagonal (A + Ra) :=
    Matrix.diagonal_add A Ra
  have hB : Matrix.diagonal B + Matrix.diagonal Rb = Matrix.diagonal (B + Rb) :=
    Matrix.diagonal_add B Rb
  have hC : Matrix.diagonal C + Matrix.diagonal Rc = Matrix.diagonal (C + Rc) :=
    Matrix.diagonal_add C Rc
  rw [hA, hB, hC]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact threeParty_coord_identity (A k) (B k) (C k) (Ra k) (Rb k) (Rc k)

/-- Exact residual expansion of the naïve $3$-party translation (Section 2.2, `main.tex:218`):
$u_3 + v_2 = \varphi(\mathbf{A}\mathbf{B}\mathbf{C}) - \varphi(\mathbf{R}_a\mathbf{R}_b\mathbf{R}_c)
- \varphi(\mathbf{A}\mathbf{R}_b\mathbf{R}_c) - \varphi(\mathbf{B}\mathbf{R}_a\mathbf{R}_c)
- \varphi(\mathbf{C}\mathbf{R}_a\mathbf{R}_b)$. -/
theorem threePartyNaive_expansion {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb rc v₂ : R)
    (hshare : ra + rb + rc =
      Matrix.trace (Matrix.diagonal Ra * Matrix.diagonal Rb * Matrix.diagonal Rc)) :
    threePartyNaiveOutput A B C Ra Rb Rc ra rb rc v₂ =
      Matrix.trace (Matrix.diagonal A * Matrix.diagonal B * Matrix.diagonal C) -
        Matrix.trace (Matrix.diagonal Ra * Matrix.diagonal Rb * Matrix.diagonal Rc) -
        Matrix.trace (Matrix.diagonal A * Matrix.diagonal Rb * Matrix.diagonal Rc) -
        Matrix.trace (Matrix.diagonal B * Matrix.diagonal Ra * Matrix.diagonal Rc) -
        Matrix.trace (Matrix.diagonal C * Matrix.diagonal Ra * Matrix.diagonal Rb) := by
  rw [threePartyNaiveOutput_eq, trace_three_diag_sum, hshare]
  ring

/-- Counterexample documenting the transcription slip in the last line of Appendix A
(`main.tex:502–503`), which writes `- φ(R_a R_b R_c) + r_a + r_b + r_c` (evaluating to `0`)
instead of `- 2 * φ(R_a R_b R_c) + r_a + r_b + r_c = - φ(R_a R_b R_c)` (as in `main.tex:218`). -/
theorem appendixA_last_line_discrepancy :
    let A : Fin 1 → ℤ := fun _ ↦ 1
    let B : Fin 1 → ℤ := fun _ ↦ 1
    let C : Fin 1 → ℤ := fun _ ↦ 1
    let Ra : Fin 1 → ℤ := fun _ ↦ 1
    let Rb : Fin 1 → ℤ := fun _ ↦ 1
    let Rc : Fin 1 → ℤ := fun _ ↦ 1
    let ra : ℤ := 1
    let rb : ℤ := 0
    let rc : ℤ := 0
    let v₂ : ℤ := 0
    let appendixALastLine : ℤ :=
      Matrix.trace (Matrix.diagonal A * Matrix.diagonal B * Matrix.diagonal C) -
        Matrix.trace (Matrix.diagonal C * Matrix.diagonal Ra * Matrix.diagonal Rb) -
        Matrix.trace (Matrix.diagonal A * Matrix.diagonal Rb * Matrix.diagonal Rc) -
        Matrix.trace (Matrix.diagonal B * Matrix.diagonal Ra * Matrix.diagonal Rc) -
        Matrix.trace (Matrix.diagonal Ra * Matrix.diagonal Rb * Matrix.diagonal Rc) +
        ra + rb + rc
    ra + rb + rc = Matrix.trace (Matrix.diagonal Ra * Matrix.diagonal Rb * Matrix.diagonal Rc) ∧
      threePartyNaiveOutput A B C Ra Rb Rc ra rb rc v₂ ≠ appendixALastLine := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp
  · rw [threePartyNaive_expansion _ _ _ _ _ _ _ _ _ _ (by simp)]
    simp

/-- Step 5 of the corrected $3$-party protocol (`main.tex:240`):
with share multiplier $2$, Claire's value $u_3$ has no
$\varphi(\mathbf{R}_a\mathbf{R}_b\mathbf{R}_c)$ residual. -/
theorem threeParty_u3_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb rc v₂ : R)
    (hshare : ra + rb + rc =
      Matrix.trace (Matrix.diagonal Ra * Matrix.diagonal Rb * Matrix.diagonal Rc)) :
    threePartyU3 A B C Ra Rb Rc ra rb rc v₂ =
      Matrix.trace (Matrix.diagonal A * Matrix.diagonal B * Matrix.diagonal C) -
        threePartyLeftovers A B C Ra Rb Rc - v₂ := by
  rw [threePartyU3_eq, trace_three_diag_sum, threePartyLeftovers_eq, hshare]
  ring

/-- Steps 6–7 of the corrected $3$-party protocol (`main.tex:241–242`):
adding the three $2$-party leftover scalar products and $v_2$ recovers
$\varphi(\mathbf{A}\mathbf{B}\mathbf{C})$. -/
theorem threeParty_correct {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B C Ra Rb Rc : ι → R) (ra rb rc v₂ : R)
    (hshare : ra + rb + rc =
      Matrix.trace (Matrix.diagonal Ra * Matrix.diagonal Rb * Matrix.diagonal Rc)) :
    threePartyOutput A B C Ra Rb Rc ra rb rc v₂ =
      Matrix.trace (Matrix.diagonal A * Matrix.diagonal B * Matrix.diagonal C) := by
  rw [threePartyOutput_eq, threeParty_u3_eq A B C Ra Rb Rc ra rb rc v₂ hshare]
  ring

/-- Each $3$-party leftover term $\varphi(\mathbf{X} \cdot \mathbf{R}_y \cdot \mathbf{R}_z)$
equals a $2$-party scalar product $\varphi(\mathbf{X} \cdot \mathbf{M}) = X \cdot M$ where
$M_k = (R_y)_k (R_z)_k$ is owned by Merlin (Section 2.3, `main.tex:228`). -/
theorem threeParty_leftover_as_twoParty {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (X Ry Rz : ι → R) :
    Matrix.trace (Matrix.diagonal X * Matrix.diagonal Ry * Matrix.diagonal Rz) =
      dotProduct X (fun k ↦ Ry k * Rz k) := by
  rw [trace_mul_three_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Section 2.5: Master $n$-party algebraic identity and recursive correctness -/

/-- Expansion of `d p₀ * ∏ x ∈ univ.erase p₀, (d x + r x)` over all subsets `S ⊆ Fin n`. -/
private theorem first_term_expand {R : Type*} [CommRing R] {n : ℕ}
    (d r : Fin n → R) (p₀ : Fin n) :
    (∏ x ∈ Finset.univ.erase p₀, (d x + r x)) * d p₀ =
      ∑ S : Finset (Fin n),
        (if p₀ ∉ S then (1 : R) else 0) * ((∏ i ∈ Sᶜ, d i) * (∏ j ∈ S, r j)) := by
  have hcomm :
      (∏ x ∈ Finset.univ.erase p₀, (d x + r x)) =
        ∏ x ∈ Finset.univ.erase p₀, (r x + d x) :=
    Finset.prod_congr rfl fun x _ ↦ add_comm (d x) (r x)
  rw [hcomm, Finset.prod_add, Finset.sum_mul]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hpow :
      (Finset.univ.erase p₀).powerset =
        Finset.univ.filter (fun S : Finset (Fin n) ↦ p₀ ∉ S) := by
    ext S
    simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_filter, true_and]
    exact ⟨fun h hp ↦ h hp rfl, fun h x hx hxp ↦ h (hxp ▸ hx)⟩
  rw [hpow]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hp₀ : p₀ ∉ S := (Finset.mem_filter.mp hS).2
  have hp₀c : p₀ ∈ Sᶜ := Finset.mem_compl.mpr hp₀
  have hsdiff : Finset.univ.erase p₀ \ S = Sᶜ.erase p₀ := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl]
  rw [hsdiff, mul_comm (∏ j ∈ S, r j), mul_assoc, mul_comm (∏ j ∈ S, r j), ← mul_assoc,
    mul_comm _ (d p₀), Finset.mul_prod_erase Sᶜ d hp₀c]

/-- Expansion of `r m * ∏ x ∈ univ.erase m, (d x + r x)` over all subsets `S ⊆ Fin n`. -/
private theorem other_term_expand {R : Type*} [CommRing R] {n : ℕ}
    (d r : Fin n → R) (m : Fin n) :
    (∏ x ∈ Finset.univ.erase m, (d x + r x)) * r m =
      ∑ S : Finset (Fin n),
        (if m ∈ S then (1 : R) else 0) * ((∏ i ∈ Sᶜ, d i) * (∏ j ∈ S, r j)) := by
  have hcomm :
      (∏ x ∈ Finset.univ.erase m, (d x + r x)) =
        ∏ x ∈ Finset.univ.erase m, (r x + d x) :=
    Finset.prod_congr rfl fun x _ ↦ add_comm (d x) (r x)
  rw [hcomm, Finset.prod_add, Finset.sum_mul]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun T _ ↦ insert m T) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or]
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hm1 : m ∉ T₁ := fun hm ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ hm)).1 rfl
    have hm2 : m ∉ T₂ := fun hm ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ hm)).1 rfl
    have h1 : (insert m T₁).erase m = T₁ := Finset.erase_insert hm1
    have h2 : (insert m T₂).erase m = T₂ := Finset.erase_insert hm2
    rw [← h1, ← h2, hEq]
  · intro S hS
    have hmS : m ∈ S := (Finset.mem_filter.mp hS).2
    refine ⟨S.erase m, ?_, Finset.insert_erase hmS⟩
    rw [Finset.mem_powerset]
    intro x hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  · intro T hT
    have hmT : m ∉ T := fun hm ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hm)).1 rfl
    have hdiff : Finset.univ.erase m \ T = (insert m T)ᶜ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl,
        Finset.mem_insert, not_or]
    rw [hdiff, Finset.prod_insert hmT]
    ring

/-- Pointwise coordinate master identity for the $n$-party pass (`n ≥ 1`):
all $1$-random-factor terms cancel identically, the all-random term has coefficient `-(n - 1)`,
and every mixed subset `S` with `2 ≤ |S| < n` has exact coefficient `-(|S| - 1)`. -/
theorem nParty_coord_master_identity {R : Type*} [CommRing R] {n : ℕ}
    (d r : Fin n → R) (p₀ : Fin n) :
    (∏ x ∈ Finset.univ.erase p₀, (d x + r x)) * d p₀ -
        (∑ m ∈ Finset.univ.erase p₀, (∏ x ∈ Finset.univ.erase m, (d x + r x)) * r m) =
      (∏ i : Fin n, d i) - ((n - 1 : ℕ) : R) * (∏ j : Fin n, r j) -
        ∑ S ∈ leftoverSubsets n,
          ((S.card - 1 : ℕ) : R) * ((∏ i ∈ Sᶜ, d i) * (∏ j ∈ S, r j)) := by
  let term : Finset (Fin n) → R := fun S ↦ (∏ i ∈ Sᶜ, d i) * (∏ j ∈ S, r j)
  have h1 := first_term_expand d r p₀
  have h2 :
      (∑ m ∈ Finset.univ.erase p₀, (∏ x ∈ Finset.univ.erase m, (d x + r x)) * r m) =
        ∑ S : Finset (Fin n), ((S.erase p₀).card : R) * term S := by
    calc
      (∑ m ∈ Finset.univ.erase p₀, (∏ x ∈ Finset.univ.erase m, (d x + r x)) * r m)
          = ∑ m ∈ Finset.univ.erase p₀, ∑ S : Finset (Fin n),
              (if m ∈ S then (1 : R) else 0) * term S := by
            refine Finset.sum_congr rfl fun m _ ↦ other_term_expand d r m
      _ = ∑ S : Finset (Fin n), ∑ m ∈ Finset.univ.erase p₀,
            (if m ∈ S then (1 : R) else 0) * term S := Finset.sum_comm
      _ = ∑ S : Finset (Fin n), ((S.erase p₀).card : R) * term S := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.sum_mul, Finset.sum_boole]
            have hfilt :
                (Finset.univ.erase p₀).filter (fun m ↦ m ∈ S) = S.erase p₀ := by
              ext m
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            rw [hfilt]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hcoeff :
      ∀ S : Finset (Fin n),
        (if p₀ ∉ S then (1 : R) else 0) * term S - ((S.erase p₀).card : R) * term S =
          (if S = ∅ then term S
           else if S = Finset.univ then -(((n - 1 : ℕ) : R) * term S)
           else if 2 ≤ S.card ∧ S.card < n then -(((S.card - 1 : ℕ) : R) * term S)
           else 0) := by
    intro S
    have hle : S.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ S
    by_cases h0 : S = ∅
    · subst h0
      simp
    · by_cases hu : S = Finset.univ
      · subst hu
        simp [h0, Finset.mem_univ, Finset.card_erase_of_mem, Fintype.card_fin]
      · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        have hlt : S.card < n := by
          have hne : S.card ≠ n := by
            intro hcard
            exact hu (Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using hcard))
          omega
        by_cases h2c : 2 ≤ S.card
        · simp only [h0, hu, h2c, hlt, and_self, ↓reduceIte]
          by_cases hp : p₀ ∈ S
          · simp [hp, Finset.card_erase_of_mem hp]
          · simp only [hp, not_false_eq_true, ↓reduceIte, one_mul,
              Finset.erase_eq_of_notMem hp]
            have hsc : (S.card : R) = ((S.card - 1 : ℕ) : R) + 1 := by
              have : S.card = S.card - 1 + 1 := by omega
              conv_lhs => rw [this]
              push_cast
              ring
            rw [hsc]
            ring
        · have hc1 : S.card = 1 := by omega
          simp only [h0, hu, h2c, false_and, ↓reduceIte]
          by_cases hp : p₀ ∈ S
          · simp [hp, Finset.card_erase_of_mem hp, hc1]
          · simp [hp, hc1]
  have hsum_eq :
      (∑ S : Finset (Fin n),
          ((if p₀ ∉ S then (1 : R) else 0) * term S - ((S.erase p₀).card : R) * term S)) =
        ∑ S : Finset (Fin n),
          (if S = ∅ then term S
           else if S = Finset.univ then -(((n - 1 : ℕ) : R) * term S)
           else if 2 ≤ S.card ∧ S.card < n then -(((S.card - 1 : ℕ) : R) * term S)
           else 0) :=
    Finset.sum_congr rfl fun S _ ↦ hcoeff S
  rw [hsum_eq]
  have hne_eu : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have : p₀ ∈ (∅ : Finset (Fin n)) := h ▸ Finset.mem_univ p₀
    exact Finset.notMem_empty p₀ this
  have hsplit :
      (∑ S : Finset (Fin n),
          (if S = ∅ then term S
           else if S = Finset.univ then -(((n - 1 : ℕ) : R) * term S)
           else if 2 ≤ S.card ∧ S.card < n then -(((S.card - 1 : ℕ) : R) * term S)
           else 0)) =
        term ∅ + (-(((n - 1 : ℕ) : R) * term Finset.univ)) +
          ∑ S ∈ leftoverSubsets n, -(((S.card - 1 : ℕ) : R) * term S) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    have huniv_mem : (Finset.univ : Finset (Fin n)) ∈ Finset.univ.erase ∅ :=
      Finset.mem_erase.mpr ⟨hne_eu.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ huniv_mem]
    simp only [↓reduceIte, hne_eu.symm]
    rw [add_assoc]
    congr 1
    rw [leftoverSubsets_eq_filter, Finset.sum_filter]
    have hrest :
        (∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin n))).erase Finset.univ,
            (if S = ∅ then term S
             else if S = Finset.univ then -(((n - 1 : ℕ) : R) * term S)
             else if 2 ≤ S.card ∧ S.card < n then -(((S.card - 1 : ℕ) : R) * term S)
             else 0)) =
          ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin n))).erase Finset.univ,
            (if 2 ≤ S.card ∧ S.card < n then -(((S.card - 1 : ℕ) : R) * term S) else 0) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have h1' : S ≠ Finset.univ := (Finset.mem_erase.mp hS).1
      have h2' : S ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1
      simp [h1', h2']
    rw [hrest]
    symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    rw [← Finset.add_sum_erase _ _ huniv_mem]
    simp [Fintype.card_fin]
  rw [hsplit, Finset.sum_neg_distrib]
  have ht0 : term ∅ = ∏ i : Fin n, d i := by simp [term]
  have htu : term Finset.univ = ∏ j : Fin n, r j := by simp [term]
  rw [ht0, htu]
  ring

/-- Master algebraic expansion of the $n$-party sequential pass (Section 2.5, `main.tex:260–262`):
for any $n \ge 1$ and valid additive shares `∑ i, r i = φ(∏ i, R_i)`,
$$u_n = \varphi\left(\prod_{i=1}^n \mathbf{D}_i\right) - \sum_{2 \le |S| < n} (|S| - 1) \cdot
\varphi\left(\prod_{i \notin S} \mathbf{D}_i \prod_{j \in S} \mathbf{R}_j\right) - v_2.$$ -/
theorem nParty_accum_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 0 < n)
    (hshare : (∑ i : Fin n, r i) = Matrix.trace (diagProduct Rvec)) :
    partyAccumFinal D Rvec r v₂ hn =
      Matrix.trace (diagProduct D) -
        (∑ S ∈ leftoverSubsets n, ((S.card - 1 : ℕ) : R) * leftoverMatrixTerm D Rvec S) - v₂ := by
  rw [partyAccumFinal_eq, hshare, trace_diagProduct, trace_diagProduct,
    multiScalarProduct_eq_sum_prod, multiScalarProduct_eq_sum_prod]
  simp only [orderedMatrixProd_maskedDiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    leftoverMatrixTerm_eq_sum]
  rw [Finset.sum_comm (s := Finset.univ.erase (⟨0, hn⟩ : Fin n)) (t := (Finset.univ : Finset ι))]
  rw [← Finset.sum_sub_distrib]
  have hcoord :
      (∑ k : ι,
          ((∏ i ∈ Finset.univ.erase ⟨0, hn⟩, (D i k + Rvec i k)) * D ⟨0, hn⟩ k -
            ∑ m ∈ Finset.univ.erase ⟨0, hn⟩,
              (∏ i ∈ Finset.univ.erase m, (D i k + Rvec i k)) * Rvec m k)) =
        ∑ k : ι,
          ((∏ i : Fin n, D i k) - ((n - 1 : ℕ) : R) * (∏ j : Fin n, Rvec j k) -
            ∑ S ∈ leftoverSubsets n,
              ((S.card - 1 : ℕ) : R) * ((∏ i ∈ Sᶜ, D i k) * (∏ j ∈ S, Rvec j k))) := by
    refine Finset.sum_congr rfl fun k _ ↦
      nParty_coord_master_identity (fun i ↦ D i k) (fun i ↦ Rvec i k) ⟨0, hn⟩
  rw [hcoord]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := leftoverSubsets n)]
  have hmul :
      (∑ S ∈ leftoverSubsets n,
          ∑ k : ι, ((S.card - 1 : ℕ) : R) * ((∏ i ∈ Sᶜ, D i k) * (∏ j ∈ S, Rvec j k))) =
        ∑ S ∈ leftoverSubsets n,
          ((S.card - 1 : ℕ) : R) * ∑ k : ι, (∏ i ∈ Sᶜ, D i k) * (∏ j ∈ S, Rvec j k) := by
    refine Finset.sum_congr rfl fun S _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hmul]
  ring

/-- General residual identity for the naïve unscaled $n$-party pass (Section 2.3, `main.tex:226`):
adding `r_i` once instead of `(n - 1) * r_i` leaves an extra residual term
`-(n - 2) * φ(∏ i, R_i)` for every $n \ge 2$. -/
theorem naivePartyAccum_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {n : ℕ}
    (D Rvec : Fin n → ι → R) (r : Fin n → R) (v₂ : R) (hn : 2 ≤ n)
    (hshare : (∑ i : Fin n, r i) = Matrix.trace (diagProduct Rvec)) :
    naivePartyAccumFinal D Rvec r v₂ (by omega) =
      Matrix.trace (diagProduct D) -
        ((n - 2 : ℕ) : R) * Matrix.trace (diagProduct Rvec) -
        (∑ S ∈ leftoverSubsets n, ((S.card - 1 : ℕ) : R) * leftoverMatrixTerm D Rvec S) - v₂ := by
  have hdiff :
      naivePartyAccumFinal D Rvec r v₂ (by omega) =
        partyAccumFinal D Rvec r v₂ (by omega) -
          ((n - 2 : ℕ) : R) * Matrix.trace (diagProduct Rvec) := by
    rw [naivePartyAccumFinal_eq, partyAccumFinal_eq, hshare]
    have hnat : ((n - 1 : ℕ) : R) = ((n - 2 : ℕ) : R) + 1 := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this]
      push_cast
      ring
    rw [hnat]
    ring
  rw [hdiff, nParty_accum_eq D Rvec r v₂ (by omega) hshare]
  ring

/-- Explicit $4$-party leftover decomposition (Section 3.2, `main.tex:343`):
for $n = 4$, the leftover sum decomposes into the $\binom{4}{2} = 6$ weight-$1$ terms
with $2$ random-matrix factors and the $\binom{4}{3} = 4$ weight-$2$ terms with $3$
random-matrix factors. -/
theorem fourParty_leftover_decomposition {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (D Rvec : Fin 4 → ι → R) :
    (∑ S ∈ leftoverSubsets 4, ((S.card - 1 : ℕ) : R) * leftoverMatrixTerm D Rvec S) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2),
          leftoverMatrixTerm D Rvec S) +
        2 * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3),
          leftoverMatrixTerm D Rvec S) := by
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2))
        (Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3)) := by
    rw [Finset.disjoint_filter]
    intro S _ h2 h3
    omega
  have hunion :
      leftoverSubsets 4 =
        Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2) ∪
          Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3) := by
    ext S
    simp only [mem_leftoverSubsets_iff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hc : S.card = 2 := (Finset.mem_filter.mp hS).2
    simp [hc]
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hc : S.card = 3 := (Finset.mem_filter.mp hS).2
    simp [hc]

/-- **Main Recursive Correctness Theorem** (Section 2.5, `main.tex:251–266`):
for every $n \ge 2$, every finite index set `ι`, every commutative ring `R`, every tuple of
private vectors `D : Fin n → ι → R`, and every valid recursive randomness tree
`rand : ProtocolRandomness ι R n`, the recursive protocol `nPartyEval D rand` computes
$\varphi(\mathbf{D}_1 \cdots \mathbf{D}_n) = \sum_{k \in \iota} \prod_{i : \mathrm{Fin}\,n} D_{i,k}$
exactly. -/
theorem nPartyEval_correct {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] :
    ∀ {n : ℕ} (D : Fin n → ι → R) (rand : ProtocolRandomness ι R n),
      nPartyEval D rand = Matrix.trace (diagProduct D)
  | 2, D, .base Ra Rb ra rb v₂ hshare => by
      rw [nPartyEval_base, duZhan_correct (D 0) (D 1) Ra Rb ra rb v₂ hshare, trace_diagProduct,
        multiScalarProduct_two]
  | n, D, .step hn Rvec r v₂ hshare sub => by
      rw [nPartyEval_step, nParty_accum_eq D Rvec r v₂ (by omega) hshare]
      have hcorr :
          (∑ S ∈ (leftoverSubsets n).attach,
              ((S.1.card - 1 : ℕ) : R) *
                nPartyEval (subprotocolVectors D Rvec S.1)
                  (sub S.1 (mem_leftoverSubsets_iff.mp S.2).1
                    (mem_leftoverSubsets_iff.mp S.2).2)) =
            ∑ S ∈ leftoverSubsets n, ((S.card - 1 : ℕ) : R) * leftoverMatrixTerm D Rvec S := by
        rw [← Finset.sum_attach (s := leftoverSubsets n)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [nPartyEval_correct (subprotocolVectors D Rvec S.1)
          (sub S.1 (mem_leftoverSubsets_iff.mp S.2).1 (mem_leftoverSubsets_iff.mp S.2).2),
          trace_diagProduct, multiScalarProduct_subprotocolVectors]
      rw [hcorr]
      ring

/-- Corollary: `nPartyEval D rand` equals the multilinear scalar product
`multiScalarProduct D = ∑ k, ∏ i, D i k`. -/
theorem nPartyEval_eq_multiScalarProduct {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {n : ℕ} (D : Fin n → ι → R) (rand : ProtocolRandomness ι R n) :
    nPartyEval D rand = multiScalarProduct D := by
  rw [nPartyEval_correct, trace_diagProduct]

/-- Unconditional non-degenerate witness for `nPartyEval_correct` at $n = 4$ parties on
$3$-dimensional integer vectors with nonzero masks and nonzero output. -/
theorem nPartyEval_nondegenerate_witness :
    let D : Fin 4 → Fin 3 → ℤ :=
      ![![1, 2, 3], ![2, 1, 1], ![3, 0, 2], ![1, 5, 4]]
    let rand : ProtocolRandomness (Fin 3) ℤ 4 :=
      ProtocolRandomness.uniformConst 7 11 4 (by omega)
    nPartyEval D rand = 30 ∧ multiScalarProduct D = 30 := by
  dsimp only
  have h1 : multiScalarProduct (![![1, 2, 3], ![2, 1, 1], ![3, 0, 2], ![1, 5, 4]] :
      Fin 4 → Fin 3 → ℤ) = 30 := by
    rw [multiScalarProduct_eq_sum_prod]
    simp [Fin.sum_univ_three, Fin.prod_univ_four]
  exact ⟨(nPartyEval_eq_multiScalarProduct _ _).trans h1, h1⟩

/-! ### Counterexamples documenting Algorithm 1 pseudocode discrepancies (`main.tex:270–313`) -/

/-- Counterexample 1 for Algorithm 1 (`main.tex:295`):
subtracting the leftover subprotocol results (`y ← y - nPartyScalarProduct(subprotocol)`)
instead of adding them fails already at $n = 3$ on $1$-dimensional integer vectors. -/
theorem algorithm1_sign_counterexample_three :
    let D : Fin 3 → Fin 1 → ℤ := fun _ _ ↦ 1
    let Rvec : Fin 3 → Fin 1 → ℤ := fun _ _ ↦ 1
    let r : Fin 3 → ℤ := ![1, 0, 0]
    let v₂ : ℤ := 0
    (∑ i : Fin 3, r i) = Matrix.trace (diagProduct Rvec) ∧
      algorithm1SubtractedOutput D Rvec r v₂ (by omega) ≠ Matrix.trace (diagProduct D) := by
  dsimp only
  have hshare : (∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ℤ) i) =
      Matrix.trace (diagProduct (fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℤ))) := by
    rw [trace_diagProduct, multiScalarProduct_eq_sum_prod]
    simp [Fin.sum_univ_three]
  refine ⟨hshare, ?_⟩
  rw [algorithm1SubtractedOutput_eq, nParty_accum_eq _ _ _ _ (by omega) hshare]
  have hsum :
      (∑ S ∈ leftoverSubsets 3,
          ((S.card - 1 : ℕ) : ℤ) *
            leftoverMatrixTerm (fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℤ))
              (fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℤ)) S) = 3 := by
    have hcard : (leftoverSubsets 3).card = 3 := by
      rw [leftoverSubsets_eq_filter]
      decide
    have hterm :
        ∀ S ∈ leftoverSubsets 3,
          ((S.card - 1 : ℕ) : ℤ) *
            leftoverMatrixTerm (fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℤ))
              (fun (_ : Fin 3) (_ : Fin 1) ↦ (1 : ℤ)) S = 1 := by
      intro S hS
      have hc : S.card = 2 := by
        have := mem_leftoverSubsets_iff.mp hS
        omega
      simp [leftoverMatrixTerm_eq_sum, hc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard]
    norm_num
  rw [hsum, trace_diagProduct, multiScalarProduct_eq_sum_prod]
  simp

/-- Counterexample 2 for Algorithm 1 (`main.tex:295` vs. Section 3.2, `main.tex:343`):
even after correcting the sign from `-` to `+`, summing each distinct leftover subprotocol
with weight `1` instead of `(|S| - 1)` fails at $n = 4$, missing one copy of each of the four
$3$-random-factor terms. -/
theorem algorithm1_unweighted_counterexample_four :
    let D : Fin 4 → Fin 1 → ℤ := fun _ _ ↦ 1
    let Rvec : Fin 4 → Fin 1 → ℤ := fun _ _ ↦ 1
    let r : Fin 4 → ℤ := ![1, 0, 0, 0]
    let v₂ : ℤ := 0
    (∑ i : Fin 4, r i) = Matrix.trace (diagProduct Rvec) ∧
      algorithm1UnweightedOutput D Rvec r v₂ (by omega) ≠ Matrix.trace (diagProduct D) := by
  dsimp only
  have hshare : (∑ i : Fin 4, (![1, 0, 0, 0] : Fin 4 → ℤ) i) =
      Matrix.trace (diagProduct (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ))) := by
    rw [trace_diagProduct, multiScalarProduct_eq_sum_prod]
    simp [Fin.sum_univ_four]
  refine ⟨hshare, ?_⟩
  rw [algorithm1UnweightedOutput_eq, nParty_accum_eq _ _ _ _ (by omega) hshare,
    fourParty_leftover_decomposition]
  have h2 :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2),
          leftoverMatrixTerm (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ))
            (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ)) S) = 6 := by
    have hcard : (Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2)).card = 6 := by decide
    have hterm :
        ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2),
          leftoverMatrixTerm (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ))
            (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ)) S = 1 := by
      intro S _
      simp [leftoverMatrixTerm_eq_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard]
    norm_num
  have h3 :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3),
          leftoverMatrixTerm (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ))
            (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ)) S) = 4 := by
    have hcard : (Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3)).card = 4 := by decide
    have hterm :
        ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3),
          leftoverMatrixTerm (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ))
            (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ)) S = 1 := by
      intro S _
      simp [leftoverMatrixTerm_eq_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard]
    norm_num
  have hall :
      (∑ S ∈ leftoverSubsets 4,
          leftoverMatrixTerm (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ))
            (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ)) S) = 10 := by
    have hcard : (leftoverSubsets 4).card = 10 := by
      rw [leftoverSubsets_eq_filter]
      decide
    have hterm :
        ∀ S ∈ leftoverSubsets 4,
          leftoverMatrixTerm (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ))
            (fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℤ)) S = 1 := by
      intro S _
      simp [leftoverMatrixTerm_eq_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard]
    norm_num
  rw [h2, h3, hall, trace_diagProduct, multiScalarProduct_eq_sum_prod]
  simp

/-- Counterexample 3 for Algorithm 1 (`determineSubprotocols`, `main.tex:303–309`):
at $n = 3$, selecting $k$-sized subsets $T \subseteq \mathcal{D}$ for $2 \le k < 3$ yields
subsets $T$ with $|T| = 2$ and $|T^c| = 1$ (selecting two $\mathbf{D}_i$'s and one
$\mathbf{R}_j$, whose terms already cancelled in $u_3$ and whose unmerged product has size $3$),
disjoint from the actual leftover subsets $S$ with $|S| = 2$ random matrices. -/
theorem algorithm1_selection_counterexample_three :
    ∀ T ∈ algorithm1SelectedDSubsets 3, Tᶜ ∉ leftoverSubsets 3 ∧ Tᶜ.card = 1 := by
  intro T hT
  have hcard : T.card = 2 := by
    have hmem := mem_algorithm1SelectedDSubsets_iff.mp hT
    omega
  have hc : Tᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  refine ⟨?_, hc⟩
  rw [mem_leftoverSubsets_iff]
  omega

/-! ### Appendix B: Full $3$-party worked numerical example (`main.tex:506–744`) -/

/-- Private vectors $\mathbf{A}, \mathbf{B}, \mathbf{C}$ from Appendix B (`main.tex:510–527`). -/
def appendixBData : Fin 3 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![0, 1, 1], ![1, 0, 1]]

/-- Explicit table equality for `appendixBData`. -/
theorem appendixBData_eq : appendixBData = ![![1, 1, 1], ![0, 1, 1], ![1, 0, 1]] := by
  rw [appendixBData]

/-- Random mask vectors $\mathbf{R}_a, \mathbf{R}_b, \mathbf{R}_c$ from Appendix B
(`main.tex:534–551`). -/
def appendixBMasks : Fin 3 → Fin 3 → ℤ :=
  ![![172, 243, 136], ![274, 356, 180], ![341, 357, 69]]

/-- Explicit table equality for `appendixBMasks`. -/
theorem appendixBMasks_eq :
    appendixBMasks = ![![172, 243, 136], ![274, 356, 180], ![341, 357, 69]] := by
  rw [appendixBMasks]

/-- Secret shares $(r_a, r_b, r_c)$ from Appendix B (`main.tex:553`). -/
def appendixBShares : Fin 3 → ℤ :=
  ![8015322, 10543269, 30084533]

/-- Target value $\varphi(\mathbf{A}\mathbf{B}\mathbf{C}) = 1$ (`main.tex:529`). -/
theorem appendixB_target : Matrix.trace (diagProduct appendixBData) = 1 := by
  rw [trace_diagProduct, multiScalarProduct_eq_sum_prod]
  decide

/-- Mask product trace $\varphi(\mathbf{R}_a\mathbf{R}_b\mathbf{R}_c) = 48643124$ and share sum
$r_a + r_b + r_c = 48643124$ (`main.tex:553`). -/
theorem appendixB_share_sum :
    Matrix.trace (diagProduct appendixBMasks) = 48643124 ∧
      (∑ i : Fin 3, appendixBShares i) = Matrix.trace (diagProduct appendixBMasks) := by
  rw [trace_diagProduct, multiScalarProduct_eq_sum_prod]
  decide

/-- Step $u_1 = 16264468$ in Appendix B (`main.tex:575–600`). -/
theorem appendixB_u1_eq :
    partyAccumStepWith appendixBData appendixBMasks appendixBShares 2 3 0 (by omega) =
      16264468 := by
  rw [partyAccumStepWith_zero, orderedMatrixProd_maskedDiag, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  decide

/-- Step $u_2 = -11597126$ in Appendix B (`main.tex:606–633`). -/
theorem appendixB_u2_eq :
    partyAccumStepWith appendixBData appendixBMasks appendixBShares 2 3 1 (by omega) =
      -11597126 := by
  rw [partyAccumStepWith_succ, appendixB_u1_eq, orderedMatrixProd_maskedDiag,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  decide

/-- Step $u_3 = -400691$ in Appendix B (`main.tex:638–664`). -/
theorem appendixB_u3_eq :
    partyAccumFinal appendixBData appendixBMasks appendixBShares 3 (by omega) = -400691 := by
  have hstep :
      partyAccumFinal appendixBData appendixBMasks appendixBShares 3 (by omega) =
        partyAccumStepWith appendixBData appendixBMasks appendixBShares 2 3 2 (by omega) := by
    rw [partyAccumFinal_eq_step]
    norm_num
  rw [hstep, partyAccumStepWith_succ, appendixB_u2_eq, orderedMatrixProd_maskedDiag,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  decide

/-- The three leftover $2$-party scalar products in Appendix B equal $232946$, $96135$, and
$71608$ (`main.tex:680–738`). -/
theorem appendixB_leftovers_eq :
    leftoverMatrixTerm appendixBData appendixBMasks {1, 2} = 232946 ∧
      leftoverMatrixTerm appendixBData appendixBMasks {0, 2} = 96135 ∧
      leftoverMatrixTerm appendixBData appendixBMasks {0, 1} = 71608 := by
  simp only [leftoverMatrixTerm_eq_sum]
  decide

/-- Final helper $h = u_3 + 232946 + 96135 + 71608 = -2$ and output $h + v_2 = 1$ in Appendix B
(`main.tex:738–743`). -/
theorem appendixB_final_eq :
    let h := partyAccumFinal appendixBData appendixBMasks appendixBShares 3 (by omega) +
      leftoverMatrixTerm appendixBData appendixBMasks {1, 2} +
      leftoverMatrixTerm appendixBData appendixBMasks {0, 2} +
      leftoverMatrixTerm appendixBData appendixBMasks {0, 1}
    h = -2 ∧ h + 3 = Matrix.trace (diagProduct appendixBData) := by
  dsimp only
  rw [appendixB_u3_eq, appendixB_leftovers_eq.1, appendixB_leftovers_eq.2.1,
    appendixB_leftovers_eq.2.2, appendixB_target]
  norm_num

end Papers.arxiv_2112_09436
