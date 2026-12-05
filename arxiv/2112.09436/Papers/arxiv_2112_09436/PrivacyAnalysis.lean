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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2112_09436.AlgebraicCorrectness
public import Papers.arxiv_2112_09436.Defs
public import Papers.arxiv_2112_09436.Security
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Privacy Analysis of the $3$-Party Protocol and Section 3.2.2 Optimization Shortcut

Formally evaluates the two privacy claims in Sections 3.1 and 3.2.2 of van Daalen, Ippel,
Dekker, and Bermejo, *Privacy Preserving $n$-Party Scalar Product Protocol* (`arXiv:2112.09436`,
`main.tex:241, 337, 441`):

1. **Clear-output $3$-party protocol (`main.tex:241, 337`)**:
   In Section 2.4 Step 6 (`main.tex:241`), the three leftover $2$-party subprotocol outputs
   $L_1 = \varphi(\mathbf{A}\mathbf{R}_b\mathbf{R}_c)$,
   $L_2 = \varphi(\mathbf{B}\mathbf{R}_a\mathbf{R}_c)$, and
   $L_3 = \varphi(\mathbf{C}\mathbf{R}_a\mathbf{R}_b)$ are revealed in the clear to Claire.
   We prove that, contrary to the equal-security claim in Section 3.1 (`main.tex:337`),
   Claire's view is **not** semi-honest simulatable for any modulus $q \ge 2$ and any dimension
   $m \ge 1$ — even with an honest commodity server and zero collusion. For $m = 1$ over any
   field, Claire deterministically recovers both Alice's and Bob's private inputs from her view
   alone.
2. **Secret-shared repair (`threePartySharedExecDist`)**:
   When the leftover $2$-party subprotocols instead deliver additive secret shares
   $(L_j - w_j, w_j)$ split between Claire and Bob (stopping each $2$-party Du–Zhan subprotocol
   prior to final reconstruction), the repaired $3$-party protocol computes the exact $3$-party
   scalar product and achieves perfect single-party semi-honest privacy (exact Goldreich joint
   view-and-output simulation) against Bob alone, Alice alone, and Claire alone.
3. **Section 3.2.2 mask-product shortcut (`main.tex:441`)**:
   Sharing $\mathbf{R}_b \cdot \mathbf{R}_c$ directly with Alice is neither uniformly
   distributed nor leakage-free: over `ZMod q` ($q \ge 2$), the product of two independent
   uniform elements puts strictly more than $1/q$ mass at $0$, Alice distinguishes
   $(B, C) = (0, 0)$ from $(0, e_0)$ with probability gap $1 - 1/q \ge 1/2$ even when $A = 0$,
   and for binary inputs $B_k, C_k \in \{0, 1\}$ Alice uniquely recovers both private bits
   whenever $\hat{B}_k, \hat{C}_k \notin \{0, 1\}$, $\hat{B}_k \neq \hat{C}_k$, and
   $\hat{B}_k + \hat{C}_k \neq 1$ (and on Appendix B's concrete example, uniquely recovers
   coordinates $0$ and $2$ and narrows coordinate $1$, where $\hat{B}_1 = \hat{C}_1 = 357$,
   to $\{(1, 0), (0, 1)\}$).

## Main definitions

* `Papers.arxiv_2112_09436.claireRecoverA`, `Papers.arxiv_2112_09436.claireRecoverB`:
  deterministic algebraic recovery of $(A, B)$ from Claire's clear-output view at $m = 1$.
* `Papers.arxiv_2112_09436.ThreePartyBobView`,
  `Papers.arxiv_2112_09436.ThreePartyAliceView`,
  `Papers.arxiv_2112_09436.ThreePartyClearClaireView`,
  `Papers.arxiv_2112_09436.threePartyClearExecDist`: exact views and execution distribution of
  the literal clear-output $3$-party protocol (Section 2.4, `main.tex:235–243`).
* `Papers.arxiv_2112_09436.ThreePartySharedBobView`,
  `Papers.arxiv_2112_09436.ThreePartySharedClaireView`,
  `Papers.arxiv_2112_09436.threePartySharedExecDist`: repaired $3$-party protocol with
  additively secret-shared subprotocol outputs, together with single-party simulators.
* `Papers.arxiv_2112_09436.prodUniform`,
  `Papers.arxiv_2112_09436.aliceShortcutViewDist`: distributions for the Section 3.2.2
  mask-product sharing shortcut.

## Main results

* `Papers.arxiv_2112_09436.threePartyClear_claire_recovers_inputs`: exact non-colluding
  recovery of both $A$ and $B$ by Claire at $m = 1$ over any field.
* `Papers.arxiv_2112_09436.threePartyClearExecDist_correct`,
  `Papers.arxiv_2112_09436.threePartyClear_claire_distinguish_gap`,
  `Papers.arxiv_2112_09436.threePartyClear_not_simulatable`: correctness and formal disproof
  of single-party semi-honest privacy for the literal clear-output $3$-party protocol
  (`main.tex:241, 337`).
* `Papers.arxiv_2112_09436.threePartySharedExecDist_correct`,
  `Papers.arxiv_2112_09436.threePartyShared_bob_simulatable`,
  `Papers.arxiv_2112_09436.threePartyShared_alice_simulatable`,
  `Papers.arxiv_2112_09436.threePartyShared_claire_simulatable`: correctness and perfect
  single-party semi-honest privacy of the secret-shared repair against every single party.
* `Papers.arxiv_2112_09436.prodUniform_not_uniform`,
  `Papers.arxiv_2112_09436.sharedMaskProduct_distinguishing_gap`,
  `Papers.arxiv_2112_09436.sharedMaskProduct_binary_unique_recovery`,
  `Papers.arxiv_2112_09436.appendixB_shortcut_leaks_bits`: formal refutations of the
  Section 3.2.2 shortcut security claim (`main.tex:441`).
-/

public section

namespace Papers.arxiv_2112_09436

open scoped ENNReal

/-! ### Part 1: Non-colluding exact input recovery by Claire at $m = 1$ (`main.tex:241, 337`) -/

/-- Algebraic recovery of $A B$ from Claire's view $(C, R_c, \hat{A}, \hat{B}, L_1, L_2, L_3)$
in the $1$-dimensional clear-output $3$-party protocol (`main.tex:241`). -/
def claireRecoverAB {F : Type*} [Field F] (C Rc Ahat Bhat L₁ L₂ L₃ : F) : F :=
  Ahat * Bhat - (L₁ / Rc + L₂ / Rc + L₃ / C)

/-- Algebraic recovery of Alice's private scalar $A$ from Claire's view alone (`main.tex:241`). -/
def claireRecoverA {F : Type*} [Field F] (C Rc Ahat Bhat L₁ L₂ L₃ : F) : F :=
  (L₁ / Rc + claireRecoverAB C Rc Ahat Bhat L₁ L₂ L₃) / Bhat

/-- Algebraic recovery of Bob's private scalar $B$ from Claire's view alone (`main.tex:241`). -/
def claireRecoverB {F : Type*} [Field F] (C Rc Ahat Bhat L₁ L₂ L₃ : F) : F :=
  (L₂ / Rc + claireRecoverAB C Rc Ahat Bhat L₁ L₂ L₃) / Ahat

/-- **Exact Non-Colluding Recovery by Claire ($m = 1$)** (`main.tex:241, 337`):
over any field `F`, when $m = 1$ and $C, R_c, \hat{A}, \hat{B} \neq 0$, receiving the three
leftover values $L_1 = A R_b R_c$, $L_2 = B R_a R_c$, $L_3 = C R_a R_b$ in the clear allows
Claire alone — with zero collusion — to recover both Alice's input $A$ and Bob's input $B$
exactly. -/
theorem threePartyClear_claire_recovers_inputs {F : Type*} [Field F]
    (A B C Ra Rb Rc : F)
    (hC : C ≠ 0) (hRc : Rc ≠ 0) (hAhat : A + Ra ≠ 0) (hBhat : B + Rb ≠ 0) :
    claireRecoverA C Rc (A + Ra) (B + Rb) (A * Rb * Rc) (B * Ra * Rc) (C * Ra * Rb) = A ∧
      claireRecoverB C Rc (A + Ra) (B + Rb) (A * Rb * Rc) (B * Ra * Rc) (C * Ra * Rb) = B := by
  have hAB :
      claireRecoverAB C Rc (A + Ra) (B + Rb) (A * Rb * Rc) (B * Ra * Rc) (C * Ra * Rb) =
        A * B := by
    rw [claireRecoverAB]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [claireRecoverA, hAB]
    field_simp
    ring
  · rw [claireRecoverB, hAB]
    field_simp
    ring

/-- Concrete non-degenerate witness over `ℚ` for `threePartyClear_claire_recovers_inputs`. -/
theorem threePartyClear_claire_recovery_witness :
    claireRecoverA (3 : ℚ) 17 (5 + 11) (7 + 13) (5 * 13 * 17) (7 * 11 * 17) (3 * 11 * 13) = 5 ∧
      claireRecoverB (3 : ℚ) 17 (5 + 11) (7 + 13) (5 * 13 * 17) (7 * 11 * 17) (3 * 11 * 13) = 7 :=
  threePartyClear_claire_recovers_inputs (5 : ℚ) 7 3 11 13 17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Part 2: Literal clear-output $3$-party protocol (`main.tex:235–243, 337`) -/

/-- Coordinatewise triple sum `∑ k, X k * Y k * Z k` over `ZMod q`. -/
private def tripleSum {q m : ℕ} (X Y Z : Fin m → ZMod q) : ZMod q :=
  ∑ k : Fin m, X k * Y k * Z k

private theorem tripleSum_eq_trace {q m : ℕ} (X Y Z : Fin m → ZMod q) :
    tripleSum X Y Z =
      Matrix.trace (Matrix.diagonal X * Matrix.diagonal Y * Matrix.diagonal Z) := by
  rw [tripleSum, trace_mul_three_diagonal]

/-- Bob's complete view in the literal clear-output $3$-party protocol (`main.tex:235–243`). -/
@[ext] structure ThreePartyBobView (q m : ℕ) where
  /-- Bob's private input vector `B`. -/
  inputB : Fin m → ZMod q
  /-- Bob's private blinding coin `v₂`. -/
  coinV2 : ZMod q
  /-- Bob's mask `R_b` from Merlin. -/
  maskRb : Fin m → ZMod q
  /-- Bob's share `r_b` from Merlin. -/
  shareRb : ZMod q
  /-- Broadcast masked vector `Â = A + R_a` from Alice. -/
  msgAhat : Fin m → ZMod q
  /-- Broadcast masked vector `Ĉ = C + R_c` from Claire. -/
  msgChat : Fin m → ZMod q
  /-- Final masked scalar `u₃' = u₃ + L₁ + L₂ + L₃` sent by Claire in Step 6. -/
  msgU3' : ZMod q

/-- Alice's complete view in the $3$-party protocol (`main.tex:235–243`). -/
@[ext] structure ThreePartyAliceView (q m : ℕ) where
  /-- Alice's private input vector `A`. -/
  inputA : Fin m → ZMod q
  /-- Alice's mask `R_a` from Merlin. -/
  maskRa : Fin m → ZMod q
  /-- Alice's share `r_a` from Merlin. -/
  shareRa : ZMod q
  /-- Broadcast masked vector `B̂ = B + R_b` from Bob. -/
  msgBhat : Fin m → ZMod q
  /-- Broadcast masked vector `Ĉ = C + R_c` from Claire. -/
  msgChat : Fin m → ZMod q
  /-- Intermediate scalar `u₁` received from Bob in Step 3. -/
  msgU1 : ZMod q

/-- Claire's complete view in the literal clear-output $3$-party protocol (Section 2.4, Step 6,
`main.tex:241`), including the three subprotocol outputs `(L₁, L₂, L₃)` delivered in the clear.
-/
@[ext] structure ThreePartyClearClaireView (q m : ℕ) where
  /-- Claire's private input vector `C`. -/
  inputC : Fin m → ZMod q
  /-- Claire's mask `R_c` from Merlin. -/
  maskRc : Fin m → ZMod q
  /-- Claire's share `r_c` from Merlin. -/
  shareRc : ZMod q
  /-- Broadcast masked vector `Â = A + R_a` from Alice. -/
  msgAhat : Fin m → ZMod q
  /-- Broadcast masked vector `B̂ = B + R_b` from Bob. -/
  msgBhat : Fin m → ZMod q
  /-- Intermediate scalar `u₂` received from Alice in Step 4. -/
  msgU2 : ZMod q
  /-- First leftover scalar `L₁ = φ(A R_b R_c)` revealed to Claire in Step 6. -/
  leftoverL1 : ZMod q
  /-- Second leftover scalar `L₂ = φ(B R_a R_c)` revealed to Claire in Step 6. -/
  leftoverL2 : ZMod q
  /-- Third leftover scalar `L₃ = φ(C R_a R_b)` revealed to Claire in Step 6. -/
  leftoverL3 : ZMod q

/-- Randomness space for the literal $3$-party protocol:
`((Ra, Rb, Rc), (ra, rb, v₂))` with `rc := φ(Ra Rb Rc) - ra - rb` so `ra + rb + rc = φ(Ra Rb Rc)`.
-/
abbrev ThreePartyRand (q m : ℕ) :=
  ((Fin m → ZMod q) × (Fin m → ZMod q) × (Fin m → ZMod q)) × (ZMod q × ZMod q × ZMod q)

/-- Deterministic transcript-and-output map of the literal clear-output $3$-party protocol
(Section 2.4, `main.tex:235–243`). -/
def threePartyClearTranscript {q m : ℕ} (A B C : Fin m → ZMod q) (r : ThreePartyRand q m) :
    ThreePartyBobView q m × ThreePartyAliceView q m × ThreePartyClearClaireView q m × ZMod q :=
  let Ra := r.1.1; let Rb := r.1.2.1; let Rc := r.1.2.2
  let ra := r.2.1; let rb := r.2.2.1; let v₂ := r.2.2.2
  let rc := tripleSum Ra Rb Rc - ra - rb
  let Ahat := A + Ra; let Bhat := B + Rb; let Chat := C + Rc
  let u₁ := tripleSum Ahat Chat B + 2 * rb - v₂
  let u₂ := u₁ - tripleSum Ra Bhat Chat + 2 * ra
  let L₁ := tripleSum A Rb Rc
  let L₂ := tripleSum B Ra Rc
  let L₃ := tripleSum C Ra Rb
  let u₃' := u₂ - tripleSum Rc Ahat Bhat + 2 * rc + L₁ + L₂ + L₃
  (⟨B, v₂, Rb, rb, Ahat, Chat, u₃'⟩,
    ⟨A, Ra, ra, Bhat, Chat, u₁⟩,
    ⟨C, Rc, rc, Ahat, Bhat, u₂, L₁, L₂, L₃⟩,
    u₃' + v₂)

/-- Execution distribution of the literal clear-output $3$-party protocol over `ZMod q`
(Section 2.4, `main.tex:235–243`). -/
noncomputable def threePartyClearExecDist (q m : ℕ) [NeZero q] (A B C : Fin m → ZMod q) :
    PMF (ThreePartyBobView q m × ThreePartyAliceView q m ×
      ThreePartyClearClaireView q m × ZMod q) :=
  mapPMF (uniformPMF (ThreePartyRand q m)) (threePartyClearTranscript A B C)

/-- Helper algebraic identity showing `threePartyClearTranscript` outputs
`multiScalarProduct ![A, B, C]`. -/
private theorem threePartyClear_out_eq {q m : ℕ} (A B C : Fin m → ZMod q)
    (r : ThreePartyRand q m) :
    (threePartyClearTranscript A B C r).2.2.2 = multiScalarProduct ![A, B, C] := by
  rcases r with ⟨⟨Ra, Rb, Rc⟩, ⟨ra, rb, v₂⟩⟩
  let rc := tripleSum Ra Rb Rc - ra - rb
  have hshare :
      ra + rb + rc =
        Matrix.trace (Matrix.diagonal Ra * Matrix.diagonal Rb * Matrix.diagonal Rc) := by
    rw [← tripleSum_eq_trace]
    dsimp only [rc]
    ring
  have hcorr := threeParty_correct A B C Ra Rb Rc ra rb rc v₂ hshare
  rw [threePartyOutput_eq, threePartyU3_eq, threePartyLeftovers_eq] at hcorr
  have htarget :
      Matrix.trace (Matrix.diagonal A * Matrix.diagonal B * Matrix.diagonal C) =
        multiScalarProduct ![A, B, C] := by
    rw [trace_mul_three_diagonal, multiScalarProduct_fin3]
  rw [htarget] at hcorr
  simp only [threePartyClearTranscript]
  rw [← hcorr]
  simp only [tripleSum_eq_trace]
  have hA : Matrix.diagonal (A + Ra) = Matrix.diagonal A + Matrix.diagonal Ra :=
    (Matrix.diagonal_add A Ra).symm
  have hB : Matrix.diagonal (B + Rb) = Matrix.diagonal B + Matrix.diagonal Rb :=
    (Matrix.diagonal_add B Rb).symm
  have hC : Matrix.diagonal (C + Rc) = Matrix.diagonal C + Matrix.diagonal Rc :=
    (Matrix.diagonal_add C Rc).symm
  rw [hA, hB, hC, ← hshare]
  ring

/-- **Output Correctness of `threePartyClearExecDist`** (Section 2.4, `main.tex:242`):
every execution in the support outputs `multiScalarProduct ![A, B, C]`. -/
theorem threePartyClearExecDist_correct (q m : ℕ) [NeZero q] (A B C : Fin m → ZMod q)
    {res : ThreePartyBobView q m × ThreePartyAliceView q m ×
      ThreePartyClearClaireView q m × ZMod q}
    (hres : res ∈ (threePartyClearExecDist q m A B C).support) :
    res.2.2.2 = multiScalarProduct ![A, B, C] := by
  rw [threePartyClearExecDist, mem_support_mapPMF_iff] at hres
  rcases hres with ⟨r, _, rfl⟩
  exact threePartyClear_out_eq A B C r

/-- Claire's deterministic Boolean distinguisher on her clear-output view: tests `L₁ ≠ 0`. -/
def claireClearTest {q m : ℕ} (v : ThreePartyClearClaireView q m) : Bool :=
  decide (v.leftoverL1 ≠ 0)

/-- **Quantitative Privacy Leakage of the Clear-Output $3$-Party Protocol**
(`main.tex:241, 337`):
for every modulus $q \ge 2$ and every dimension $m \ge 1$, comparing `(A, B, C) = (0, 0, 0)`
with `(A, B, C) = (e₀, 0, 0)` (which share identical Claire input `0` and identical ideal
scalar product `0`), Claire's test `claireClearTest` accepts with probability `0` on `(0, 0, 0)`
and probability at least `1 / q²` on `(e₀, 0, 0)`. -/
theorem threePartyClear_claire_distinguish_gap (q m : ℕ) [NeZero q] [NeZero m] (hq : 2 ≤ q) :
    let e0 : Fin m → ZMod q := fun k ↦ if k = 0 then 1 else 0
    multiScalarProduct (![(0 : Fin m → ZMod q), 0, 0]) = multiScalarProduct ![e0, 0, 0] ∧
      mapPMF (threePartyClearExecDist q m 0 0 0) (fun r ↦ claireClearTest r.2.2.1) true = 0 ∧
      ((q : ℝ≥0∞) ^ 2)⁻¹ ≤
        mapPMF (threePartyClearExecDist q m e0 0 0) (fun r ↦ claireClearTest r.2.2.1) true := by
  dsimp only
  let e0 : Fin m → ZMod q := fun k ↦ if k = 0 then 1 else 0
  have hout :
      multiScalarProduct (![(0 : Fin m → ZMod q), 0, 0]) = multiScalarProduct ![e0, 0, 0] := by
    simp [multiScalarProduct_fin3]
  refine ⟨hout, ?_, ?_⟩
  · rw [threePartyClearExecDist, mapPMF_comp]
    have hconst :
        ((fun r : ThreePartyBobView q m × ThreePartyAliceView q m ×
            ThreePartyClearClaireView q m × ZMod q ↦ claireClearTest r.2.2.1) ∘
            threePartyClearTranscript (0 : Fin m → ZMod q) 0 0) =
          fun _ ↦ false := by
      funext r
      simp [claireClearTest, threePartyClearTranscript, tripleSum]
    rw [hconst, mapPMF_const, PMF.pure_apply]
    simp
  · rw [threePartyClearExecDist, mapPMF_comp, mapPMF_apply, tsum_fintype]
    simp only [Function.comp_def]
    have h1ne0 : (1 : ZMod q) ≠ 0 := by
      have : Fact (1 < q) := ⟨by omega⟩
      exact one_ne_zero
    have hL1 : ∀ r : ThreePartyRand q m,
        (threePartyClearTranscript e0 0 0 r).2.2.1.leftoverL1 = r.1.2.1 0 * r.1.2.2 0 := by
      intro r
      simp only [threePartyClearTranscript, tripleSum, e0]
      rw [Finset.sum_eq_single (0 : Fin m)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum :
        (∑ r : ThreePartyRand q m,
            uniformPMF (ThreePartyRand q m) r *
              if true = claireClearTest (threePartyClearTranscript e0 0 0 r).2.2.1 then 1 else 0) =
          ((Finset.univ.filter (fun r : ThreePartyRand q m ↦
              r.1.2.1 0 * r.1.2.2 0 ≠ 0)).card : ℝ≥0∞) *
            (Fintype.card (ThreePartyRand q m) : ℝ≥0∞)⁻¹ := by
      simp only [uniformPMF_apply, claireClearTest, hL1, eq_comm (a := true), decide_eq_true_eq,
        mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change ((q : ℝ≥0∞) ^ 2)⁻¹ ≤
      ∑ r : ThreePartyRand q m,
        uniformPMF (ThreePartyRand q m) r *
          if true = claireClearTest (threePartyClearTranscript e0 0 0 r).2.2.1 then 1 else 0
    rw [hsum]
    let Sgood : Finset (ThreePartyRand q m) :=
      Finset.univ.filter (fun r : ThreePartyRand q m ↦ r.1.2.1 0 = 1 ∧ r.1.2.2 0 = 1)
    have hsub :
        Sgood ⊆ Finset.univ.filter (fun r : ThreePartyRand q m ↦ r.1.2.1 0 * r.1.2.2 0 ≠ 0) := by
      intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨hb, hc⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      rw [hb, hc, mul_one]
      exact h1ne0
    have hcard_good : Sgood.card * q ^ 2 = Fintype.card (ThreePartyRand q m) := by
      let ev : ThreePartyRand q m → ZMod q × ZMod q := fun r ↦ (r.1.2.1 0, r.1.2.2 0)
      have hfib : ∀ p : ZMod q × ZMod q,
          (Finset.univ.filter (fun r : ThreePartyRand q m ↦ ev r = p)).card = Sgood.card := by
        intro ⟨a, b⟩
        refine Finset.card_bij
          (fun r _ ↦ ((r.1.1, fun k ↦ if k = 0 then 1 else r.1.2.1 k,
            fun k ↦ if k = 0 then 1 else r.1.2.2 k), r.2)) ?_ ?_ ?_
        · intro r _
          simp [Sgood]
        · intro r₁ h1 r₂ h2 hEq
          rcases Prod.mk.inj (Finset.mem_filter.mp h1).2 with ⟨ha1, hb1⟩
          rcases Prod.mk.inj (Finset.mem_filter.mp h2).2 with ⟨ha2, hb2⟩
          rcases r₁ with ⟨⟨Ra1, Rb1, Rc1⟩, s1⟩
          rcases r₂ with ⟨⟨Ra2, Rb2, Rc2⟩, s2⟩
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨⟨rfl, hRb, hRc⟩, rfl⟩
          refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
          · funext k
            by_cases hk : k = 0
            · subst hk; exact ha1.trans ha2.symm
            · simpa [hk] using congrFun hRb k
          · funext k
            by_cases hk : k = 0
            · subst hk; exact hb1.trans hb2.symm
            · simpa [hk] using congrFun hRc k
        · intro r hr
          rcases (Finset.mem_filter.mp hr).2 with ⟨hb, hc⟩
          refine ⟨((r.1.1, fun k ↦ if k = 0 then a else r.1.2.1 k,
            fun k ↦ if k = 0 then b else r.1.2.2 k), r.2), by simp [ev], ?_⟩
          rcases r with ⟨⟨Ra, Rb, Rc⟩, s⟩
          refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
          · funext k
            by_cases hk : k = 0
            · subst hk; simpa using hb.symm
            · simp [hk]
          · funext k
            by_cases hk : k = 0
            · subst hk; simpa using hc.symm
            · simp [hk]
      have htot :
          ∑ p : ZMod q × ZMod q,
              (Finset.univ.filter (fun r : ThreePartyRand q m ↦ ev r = p)).card =
            Fintype.card (ThreePartyRand q m) := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        simp
      simp_rw [hfib] at htot
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul,
        mul_comm, ← sq] at htot
      exact htot
    have hcast :
        (Sgood.card : ℝ≥0∞) * (q : ℝ≥0∞) ^ 2 = (Fintype.card (ThreePartyRand q m) : ℝ≥0∞) := by
      exact_mod_cast hcard_good
    have hne0 : (Fintype.card (ThreePartyRand q m) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hS0 : (Sgood.card : ℝ≥0∞) ≠ 0 := by
      intro h0
      have : (Fintype.card (ThreePartyRand q m) : ℝ≥0∞) = 0 := by rw [← hcast, h0, zero_mul]
      exact hne0 this
    have hgood_eq :
        ((q : ℝ≥0∞) ^ 2)⁻¹ =
          (Sgood.card : ℝ≥0∞) * (Fintype.card (ThreePartyRand q m) : ℝ≥0∞)⁻¹ := by
      rw [← hcast, ENNReal.mul_inv (Or.inl hS0) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
        ENNReal.mul_inv_cancel hS0 (ENNReal.natCast_ne_top _), one_mul]
    rw [hgood_eq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) zero_le

/-- **Impossibility of Single-Party Semi-Honest Simulation for `threePartyClearExecDist`**
(refuting Section 3.1, `main.tex:337` for Section 2.4 Step 6, `main.tex:241`):
for every modulus $q \ge 2$ and every vector dimension $m \ge 1$, no simulator `S` given only
Claire's input `C` and the scalar product output can reproduce Claire's view distribution. -/
theorem threePartyClear_not_simulatable (q m : ℕ) [NeZero q] [NeZero m] (hq : 2 ≤ q) :
    ¬ ∃ S : (Fin m → ZMod q) → ZMod q → PMF (ThreePartyClearClaireView q m),
      ∀ A B C : Fin m → ZMod q,
        S C (multiScalarProduct ![A, B, C]) =
          mapPMF (threePartyClearExecDist q m A B C) (fun r ↦ r.2.2.1) := by
  rintro ⟨S, hS⟩
  obtain ⟨hout, h0, h1⟩ := threePartyClear_claire_distinguish_gap q m hq
  let e0 : Fin m → ZMod q := fun k ↦ if k = 0 then 1 else 0
  have hview_eq :
      mapPMF (threePartyClearExecDist q m 0 0 0) (fun r ↦ r.2.2.1) =
        mapPMF (threePartyClearExecDist q m e0 0 0) (fun r ↦ r.2.2.1) := by
    rw [← hS 0 0 0, ← hS e0 0 0, hout]
  have htest_eq :
      mapPMF (threePartyClearExecDist q m 0 0 0) (fun r ↦ claireClearTest r.2.2.1) true =
        mapPMF (threePartyClearExecDist q m e0 0 0) (fun r ↦ claireClearTest r.2.2.1) true := by
    have hcomp0 :
        mapPMF (threePartyClearExecDist q m 0 0 0) (fun r ↦ claireClearTest r.2.2.1) =
          mapPMF (mapPMF (threePartyClearExecDist q m 0 0 0) (fun r ↦ r.2.2.1)) claireClearTest :=
      (mapPMF_comp (threePartyClearExecDist q m 0 0 0) (fun r ↦ r.2.2.1) claireClearTest).symm
    have hcomp1 :
        mapPMF (threePartyClearExecDist q m e0 0 0) (fun r ↦ claireClearTest r.2.2.1) =
          mapPMF (mapPMF (threePartyClearExecDist q m e0 0 0) (fun r ↦ r.2.2.1))
            claireClearTest :=
      (mapPMF_comp (threePartyClearExecDist q m e0 0 0) (fun r ↦ r.2.2.1) claireClearTest).symm
    rw [hcomp0, hcomp1, hview_eq]
  rw [h0] at htest_eq
  rw [← htest_eq] at h1
  have hpos : (0 : ℝ≥0∞) < ((q : ℝ≥0∞) ^ 2)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q))
  exact not_lt_of_ge h1 hpos

/-! ### Part 3: Sharp repair — secret-shared subprotocol outputs restore $1$-privacy -/

/-- Bob's complete view in the repaired secret-shared $3$-party protocol, including Bob's
additive shares `(w₁, w₂, w₃)` from the three $2$-party leftover subprotocols. -/
@[ext] structure ThreePartySharedBobView (q m : ℕ) where
  /-- Bob's private input vector `B`. -/
  inputB : Fin m → ZMod q
  /-- Bob's private blinding coin `v₂`. -/
  coinV2 : ZMod q
  /-- Bob's mask `R_b` from Merlin. -/
  maskRb : Fin m → ZMod q
  /-- Bob's share `r_b` from Merlin. -/
  shareRb : ZMod q
  /-- Broadcast masked vector `Â = A + R_a`. -/
  msgAhat : Fin m → ZMod q
  /-- Broadcast masked vector `Ĉ = C + R_c`. -/
  msgChat : Fin m → ZMod q
  /-- Bob's additive shares `(w₁, w₂, w₃)` from the three $2$-party subprotocols. -/
  subShares : ZMod q × ZMod q × ZMod q
  /-- Final masked scalar `u₃'` received from Claire. -/
  msgU3' : ZMod q

/-- Claire's complete view in the repaired secret-shared $3$-party protocol, receiving additive
shares `(L₁ - w₁, L₂ - w₂, L₃ - w₃)` instead of `(L₁, L₂, L₃)` in the clear. -/
@[ext] structure ThreePartySharedClaireView (q m : ℕ) where
  /-- Claire's private input vector `C`. -/
  inputC : Fin m → ZMod q
  /-- Claire's mask `R_c` from Merlin. -/
  maskRc : Fin m → ZMod q
  /-- Claire's share `r_c` from Merlin. -/
  shareRc : ZMod q
  /-- Broadcast masked vector `Â = A + R_a`. -/
  msgAhat : Fin m → ZMod q
  /-- Broadcast masked vector `B̂ = B + R_b`. -/
  msgBhat : Fin m → ZMod q
  /-- Intermediate scalar `u₂` received from Alice. -/
  msgU2 : ZMod q
  /-- Claire's additive shares `(L₁ - w₁, L₂ - w₂, L₃ - w₃)` from the $2$-party subprotocols. -/
  subShares : ZMod q × ZMod q × ZMod q

/-- Randomness space for the repaired secret-shared $3$-party protocol:
`ThreePartyRand q m` paired with the three uniform subprotocol blinding shares `(w₁, w₂, w₃)`. -/
abbrev ThreePartySharedRand (q m : ℕ) :=
  ThreePartyRand q m × (ZMod q × ZMod q × ZMod q)

/-- Deterministic transcript-and-output map of the repaired secret-shared $3$-party protocol. -/
def threePartySharedTranscript {q m : ℕ} (A B C : Fin m → ZMod q)
    (rw : ThreePartySharedRand q m) :
    ThreePartySharedBobView q m × ThreePartyAliceView q m ×
      ThreePartySharedClaireView q m × ZMod q :=
  let r := rw.1; let w := rw.2
  let Ra := r.1.1; let Rb := r.1.2.1; let Rc := r.1.2.2
  let ra := r.2.1; let rb := r.2.2.1; let v₂ := r.2.2.2
  let rc := tripleSum Ra Rb Rc - ra - rb
  let Ahat := A + Ra; let Bhat := B + Rb; let Chat := C + Rc
  let u₁ := tripleSum Ahat Chat B + 2 * rb - v₂
  let u₂ := u₁ - tripleSum Ra Bhat Chat + 2 * ra
  let L₁ := tripleSum A Rb Rc
  let L₂ := tripleSum B Ra Rc
  let L₃ := tripleSum C Ra Rb
  let s : ZMod q × ZMod q × ZMod q := (L₁ - w.1, L₂ - w.2.1, L₃ - w.2.2)
  let u₃' := u₂ - tripleSum Rc Ahat Bhat + 2 * rc + s.1 + s.2.1 + s.2.2
  (⟨B, v₂, Rb, rb, Ahat, Chat, w, u₃'⟩,
    ⟨A, Ra, ra, Bhat, Chat, u₁⟩,
    ⟨C, Rc, rc, Ahat, Bhat, u₂, s⟩,
    u₃' + v₂ + w.1 + w.2.1 + w.2.2)

/-- Execution distribution of the repaired secret-shared $3$-party protocol over `ZMod q`. -/
noncomputable def threePartySharedExecDist (q m : ℕ) [NeZero q] (A B C : Fin m → ZMod q) :
    PMF (ThreePartySharedBobView q m × ThreePartyAliceView q m ×
      ThreePartySharedClaireView q m × ZMod q) :=
  mapPMF (uniformPMF (ThreePartySharedRand q m)) (threePartySharedTranscript A B C)

private theorem threePartyShared_u3'_eq {q m : ℕ} (A B C : Fin m → ZMod q)
    (rw : ThreePartySharedRand q m) :
    (threePartySharedTranscript A B C rw).1.msgU3' =
      multiScalarProduct ![A, B, C] - rw.1.2.2.2 - rw.2.1 - rw.2.2.1 - rw.2.2.2 := by
  have hclear := threePartyClear_out_eq A B C rw.1
  simp only [threePartySharedTranscript, threePartyClearTranscript] at hclear ⊢
  rw [← hclear]
  ring

/-- **Output Correctness of the Repaired Secret-Shared $3$-Party Protocol**:
every execution in the support outputs `multiScalarProduct ![A, B, C]`. -/
theorem threePartySharedExecDist_correct (q m : ℕ) [NeZero q] (A B C : Fin m → ZMod q)
    {res : ThreePartySharedBobView q m × ThreePartyAliceView q m ×
      ThreePartySharedClaireView q m × ZMod q}
    (hres : res ∈ (threePartySharedExecDist q m A B C).support) :
    res.2.2.2 = multiScalarProduct ![A, B, C] := by
  rw [threePartySharedExecDist, mem_support_mapPMF_iff] at hres
  rcases hres with ⟨rw, _, rfl⟩
  have hu := threePartyShared_u3'_eq A B C rw
  change (threePartySharedTranscript A B C rw).1.msgU3' + rw.1.2.2.2 + rw.2.1 + rw.2.2.1 +
      rw.2.2.2 = multiScalarProduct ![A, B, C]
  rw [hu]
  ring

/-- Single-party simulator for Bob in `threePartySharedExecDist`. -/
noncomputable def threePartySharedBobSim (q m : ℕ) [NeZero q]
    (B : Fin m → ZMod q) (out : ZMod q) : PMF (ThreePartySharedBobView q m) :=
  mapPMF (uniformPMF (ThreePartySharedRand q m)) fun rw ↦
    ⟨B, rw.1.2.2.2, rw.1.1.2.1, rw.1.2.2.1, rw.1.1.1, rw.1.1.2.2, rw.2,
      out - rw.1.2.2.2 - rw.2.1 - rw.2.2.1 - rw.2.2.2⟩

/-- Single-party simulator for Alice in `threePartySharedExecDist`. -/
noncomputable def threePartySharedAliceSim (q m : ℕ) [NeZero q] (A : Fin m → ZMod q) :
    PMF (ThreePartyAliceView q m) :=
  mapPMF (uniformPMF (ThreePartySharedRand q m)) fun rw ↦
    ⟨A, rw.1.1.1, rw.1.2.1, rw.1.1.2.1, rw.1.1.2.2, rw.1.2.2.2⟩

/-- Single-party simulator for Claire in `threePartySharedExecDist`. -/
noncomputable def threePartySharedClaireSim (q m : ℕ) [NeZero q] (C : Fin m → ZMod q) :
    PMF (ThreePartySharedClaireView q m) :=
  mapPMF (uniformPMF (ThreePartySharedRand q m)) fun rw ↦
    ⟨C, rw.1.1.2.2, rw.1.2.1, rw.1.1.1, rw.1.1.2.1, rw.1.2.2.2, rw.2⟩

/-- **Perfect Semi-Honest Privacy Against Bob** in the repaired secret-shared $3$-party
protocol (exact Goldreich joint view-and-output equality). -/
theorem threePartyShared_bob_simulatable (q m : ℕ) [NeZero q] (A B C : Fin m → ZMod q) :
    mapPMF (threePartySharedBobSim q m B (multiScalarProduct ![A, B, C]))
        (fun vB ↦ (vB, multiScalarProduct ![A, B, C])) =
      mapPMF (threePartySharedExecDist q m A B C) (fun r ↦ (r.1, r.2.2.2)) := by
  rw [threePartySharedBobSim, threePartySharedExecDist, mapPMF_comp, mapPMF_comp]
  symm
  let e : ThreePartySharedRand q m → ThreePartySharedRand q m :=
    fun ⟨⟨⟨Ra, Rb, Rc⟩, s⟩, w⟩ ↦ ⟨⟨⟨A + Ra, Rb, C + Rc⟩, s⟩, w⟩
  have hbij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨Ra, Rb, Rc⟩, s⟩, w⟩ ⟨⟨⟨Ra', Rb', Rc'⟩, s'⟩, w'⟩ h
      simp only [e, Prod.mk.injEq] at h
      rcases h with ⟨⟨⟨hRa, rfl, hRc⟩, rfl⟩, rfl⟩
      have hRa' : Ra = Ra' := add_left_cancel hRa
      have hRc' : Rc = Rc' := add_left_cancel hRc
      subst hRa' hRc'
      rfl
    · rintro ⟨⟨⟨Ahat, Rb, Chat⟩, s⟩, w⟩
      refine ⟨⟨⟨⟨Ahat - A, Rb, Chat - C⟩, s⟩, w⟩, ?_⟩
      simp only [e, Prod.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩ <;> (ext k; simp)
  refine uniformPMF_map_bijective hbij ?_
  intro rw
  have hu := threePartyShared_u3'_eq A B C rw
  simp only [Function.comp_def]
  refine Prod.ext ?_ ?_
  · refine ThreePartySharedBobView.ext rfl rfl rfl rfl rfl rfl rfl ?_
    exact hu
  · change (threePartySharedTranscript A B C rw).1.msgU3' + rw.1.2.2.2 + rw.2.1 + rw.2.2.1 +
        rw.2.2.2 = multiScalarProduct ![A, B, C]
    rw [hu]
    ring

/-- **Perfect Semi-Honest Privacy Against Alice** in the repaired secret-shared $3$-party
protocol (exact Goldreich joint view-and-output equality). -/
theorem threePartyShared_alice_simulatable (q m : ℕ) [NeZero q] (A B C : Fin m → ZMod q) :
    mapPMF (threePartySharedAliceSim q m A) (fun vA ↦ (vA, multiScalarProduct ![A, B, C])) =
      mapPMF (threePartySharedExecDist q m A B C) (fun r ↦ (r.2.1, r.2.2.2)) := by
  rw [threePartySharedAliceSim, threePartySharedExecDist, mapPMF_comp, mapPMF_comp]
  symm
  let e : ThreePartySharedRand q m → ThreePartySharedRand q m :=
    fun ⟨⟨⟨Ra, Rb, Rc⟩, ⟨ra, rb, v₂⟩⟩, w⟩ ↦
      ⟨⟨⟨Ra, B + Rb, C + Rc⟩, ⟨ra, rb, tripleSum (A + Ra) (C + Rc) B + 2 * rb - v₂⟩⟩, w⟩
  have hbij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨Ra, Rb, Rc⟩, ⟨ra, rb, v₂⟩⟩, w⟩ ⟨⟨⟨Ra', Rb', Rc'⟩, ⟨ra', rb', v₂'⟩⟩, w'⟩ h
      simp only [e, Prod.mk.injEq] at h
      rcases h with ⟨⟨⟨rfl, hRb, hRc⟩, ⟨rfl, rfl, hu⟩⟩, rfl⟩
      have hRb' : Rb = Rb' := add_left_cancel hRb
      have hRc' : Rc = Rc' := add_left_cancel hRc
      subst hRb' hRc'
      have hv : v₂ = v₂' := sub_right_inj.mp hu
      subst hv
      rfl
    · rintro ⟨⟨⟨Ra, Bhat, Chat⟩, ⟨ra, rb, u₁⟩⟩, w⟩
      refine ⟨⟨⟨⟨Ra, Bhat - B, Chat - C⟩,
        ⟨ra, rb, tripleSum (A + Ra) Chat B + 2 * rb - u₁⟩⟩, w⟩, ?_⟩
      simp only [e, Prod.mk.injEq, true_and, and_true]
      have hC : C + (Chat - C) = Chat := by ext k; simp
      refine ⟨⟨?_, hC⟩, ?_⟩
      · ext k; simp
      · rw [hC]; ring
  refine uniformPMF_map_bijective hbij ?_
  intro rw
  have hu := threePartyShared_u3'_eq A B C rw
  simp only [Function.comp_def]
  refine Prod.ext rfl ?_
  change (threePartySharedTranscript A B C rw).1.msgU3' + rw.1.2.2.2 + rw.2.1 + rw.2.2.1 +
      rw.2.2.2 = multiScalarProduct ![A, B, C]
  rw [hu]
  ring

/-- **Perfect Semi-Honest Privacy Against Claire** in the repaired secret-shared $3$-party
protocol (exact Goldreich joint view-and-output equality). -/
theorem threePartyShared_claire_simulatable (q m : ℕ) [NeZero q] (A B C : Fin m → ZMod q) :
    mapPMF (threePartySharedClaireSim q m C) (fun vC ↦ (vC, multiScalarProduct ![A, B, C])) =
      mapPMF (threePartySharedExecDist q m A B C) (fun r ↦ (r.2.2.1, r.2.2.2)) := by
  rw [threePartySharedClaireSim, threePartySharedExecDist, mapPMF_comp, mapPMF_comp]
  symm
  let e : ThreePartySharedRand q m → ThreePartySharedRand q m :=
    fun ⟨⟨⟨Ra, Rb, Rc⟩, ⟨ra, rb, v₂⟩⟩, ⟨w₁, w₂, w₃⟩⟩ ↦
      let rc := tripleSum Ra Rb Rc - ra - rb
      let u₁ := tripleSum (A + Ra) (C + Rc) B + 2 * rb - v₂
      let u₂ := u₁ - tripleSum Ra (B + Rb) (C + Rc) + 2 * ra
      let L₁ := tripleSum A Rb Rc
      let L₂ := tripleSum B Ra Rc
      let L₃ := tripleSum C Ra Rb
      ⟨⟨⟨A + Ra, B + Rb, Rc⟩, ⟨rc, rb, u₂⟩⟩, ⟨L₁ - w₁, L₂ - w₂, L₃ - w₃⟩⟩
  have hbij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨Ra, Rb, Rc⟩, ⟨ra, rb, v₂⟩⟩, ⟨w₁, w₂, w₃⟩⟩
        ⟨⟨⟨Ra', Rb', Rc'⟩, ⟨ra', rb', v₂'⟩⟩, ⟨w₁', w₂', w₃'⟩⟩ h
      simp only [e, Prod.mk.injEq] at h
      rcases h with ⟨⟨⟨hRa, hRb, rfl⟩, ⟨hrc, rfl, hu₂⟩⟩, ⟨hw1, hw2, hw3⟩⟩
      have hRa' : Ra = Ra' := add_left_cancel hRa
      have hRb' : Rb = Rb' := add_left_cancel hRb
      subst hRa' hRb'
      have hra' : ra = ra' := sub_right_inj.mp (sub_left_inj.mp hrc)
      subst hra'
      have hw1' : w₁ = w₁' := sub_right_inj.mp hw1
      have hw2' : w₂ = w₂' := sub_right_inj.mp hw2
      have hw3' : w₃ = w₃' := sub_right_inj.mp hw3
      subst hw1' hw2' hw3'
      have hv : v₂ = v₂' := sub_right_inj.mp (sub_left_inj.mp (add_right_cancel hu₂))
      subst hv
      rfl
    · rintro ⟨⟨⟨Ahat, Bhat, Rc⟩, ⟨rc, rb, u₂⟩⟩, ⟨s₁, s₂, s₃⟩⟩
      let Ra := Ahat - A
      let Rb := Bhat - B
      let ra := tripleSum Ra Rb Rc - rc - rb
      let v₂ := tripleSum Ahat (C + Rc) B + 2 * rb - tripleSum Ra Bhat (C + Rc) + 2 * ra - u₂
      let L₁ := tripleSum A Rb Rc
      let L₂ := tripleSum B Ra Rc
      let L₃ := tripleSum C Ra Rb
      refine ⟨⟨⟨⟨Ra, Rb, Rc⟩, ⟨ra, rb, v₂⟩⟩, ⟨L₁ - s₁, L₂ - s₂, L₃ - s₃⟩⟩, ?_⟩
      have hA : A + Ra = Ahat := by ext k; simp [Ra]
      have hB : B + Rb = Bhat := by ext k; simp [Rb]
      simp only [e, hA, hB, Prod.mk.injEq, true_and]
      refine ⟨⟨by dsimp only [ra]; ring, by dsimp only [v₂]; ring⟩,
        by dsimp only [L₁]; ring, by dsimp only [L₂]; ring, by dsimp only [L₃]; ring⟩
  refine uniformPMF_map_bijective hbij ?_
  intro rw
  have hu := threePartyShared_u3'_eq A B C rw
  simp only [Function.comp_def]
  refine Prod.ext rfl ?_
  change (threePartySharedTranscript A B C rw).1.msgU3' + rw.1.2.2.2 + rw.2.1 + rw.2.2.1 +
      rw.2.2.2 = multiScalarProduct ![A, B, C]
  rw [hu]
  ring

/-! ### Part 4: Formal refutation of the Section 3.2.2 mask-product shortcut (`main.tex:441`) -/

/-- Distribution of the product $R_b \cdot R_c$ of two independent uniform elements of
`ZMod q`. -/
noncomputable def prodUniform (q : ℕ) [NeZero q] : PMF (ZMod q) :=
  mapPMF (uniformPMF (ZMod q × ZMod q)) (fun p ↦ p.1 * p.2)

/-- **Non-Uniformity of Mask Products** (refuting Section 3.2.2, `main.tex:441`):
for every $q \ge 2$, the product of two independent uniform elements of `ZMod q` puts strictly
more than `1 / q` probability mass on `0` (at least `(2q - 1) / q² > 1 / q`), and therefore
is never uniformly distributed on `ZMod q`. -/
theorem prodUniform_not_uniform (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ((2 * q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 2)⁻¹ ≤ prodUniform q 0 ∧
      uniformPMF (ZMod q) 0 < prodUniform q 0 ∧
      prodUniform q ≠ uniformPMF (ZMod q) := by
  have hmass :
      prodUniform q 0 =
        ((Finset.univ.filter (fun p : ZMod q × ZMod q ↦ p.1 * p.2 = 0)).card : ℝ≥0∞) *
          ((q : ℝ≥0∞) ^ 2)⁻¹ := by
    rw [prodUniform, mapPMF_apply, tsum_fintype]
    simp only [uniformPMF_apply, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow,
      eq_comm (a := (0 : ZMod q)), mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let S₀ : Finset (ZMod q × ZMod q) :=
    Finset.univ.filter (fun p : ZMod q × ZMod q ↦ p.1 = 0 ∨ p.2 = 0)
  have hsub :
      S₀ ⊆ Finset.univ.filter (fun p : ZMod q × ZMod q ↦ p.1 * p.2 = 0) := by
    intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
    rcases (Finset.mem_filter.mp hp).2 with h1 | h2
    · rw [h1, zero_mul]
    · rw [h2, mul_zero]
  have hcardS₀ : S₀.card = 2 * q - 1 := by
    let A : Finset (ZMod q × ZMod q) := Finset.univ.filter (fun p ↦ p.1 = 0)
    let B : Finset (ZMod q × ZMod q) := Finset.univ.filter (fun p ↦ p.2 = 0)
    have hU : S₀ = A ∪ B := by ext p; simp [S₀, A, B]
    have hI : A ∩ B = {(0, 0)} := by ext ⟨a, b⟩; simp [A, B]
    have hA : A.card = q := by
      have : A = Finset.univ.image (fun b : ZMod q ↦ ((0 : ZMod q), b)) := by
        ext ⟨a, b⟩; simp [A, eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_univ, ZMod.card]
    have hB : B.card = q := by
      have : B = Finset.univ.image (fun a : ZMod q ↦ (a, (0 : ZMod q))) := by
        ext ⟨a, b⟩; simp [B, eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, ZMod.card]
    have hadd := Finset.card_union_add_card_inter A B
    rw [← hU, hI, hA, hB, Finset.card_singleton] at hadd
    omega
  have hge : ((2 * q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 2)⁻¹ ≤ prodUniform q 0 := by
    rw [hmass, ← hcardS₀]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) zero_le
  have hlt : uniformPMF (ZMod q) 0 < prodUniform q 0 := by
    rw [uniformPMF_apply, ZMod.card]
    have hqne0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
    have hrewrite : (q : ℝ≥0∞)⁻¹ = (q : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 2)⁻¹ := by
      rw [sq, ENNReal.mul_inv (Or.inl hqne0) (Or.inl hqtop), ← mul_assoc,
        ENNReal.mul_inv_cancel hqne0 hqtop, one_mul]
    rw [hrewrite]
    have hlt_nat : (q : ℝ≥0∞) < ((2 * q - 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : q < 2 * q - 1)
    have hinv_pos : (0 : ℝ≥0∞) < ((q : ℝ≥0∞) ^ 2)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.pow_ne_top hqtop)
    have hinv_top : ((q : ℝ≥0∞) ^ 2)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (pow_ne_zero 2 hqne0)
    have hmul_lt :
        (q : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 2)⁻¹ < ((2 * q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) ^ 2)⁻¹ := by
      rw [mul_comm (q : ℝ≥0∞), mul_comm ((2 * q - 1 : ℕ) : ℝ≥0∞)]
      exact ENNReal.mul_lt_mul_right (ne_of_gt hinv_pos) hinv_top hlt_nat
    exact lt_of_lt_of_le hmul_lt hge
  refine ⟨hge, hlt, ?_⟩
  intro hEq
  rw [hEq] at hlt
  exact lt_irrefl _ hlt

/-- Distribution of Alice's observable triple $(\hat{B}, \hat{C}, R_b \odot R_c)$ under the
Section 3.2.2 shortcut (`main.tex:441`) when Merlin sends $R_b \odot R_c$ directly to Alice. -/
noncomputable def aliceShortcutViewDist (q m : ℕ) [NeZero q] (B C : Fin m → ZMod q) :
    PMF ((Fin m → ZMod q) × (Fin m → ZMod q) × (Fin m → ZMod q)) :=
  mapPMF (uniformPMF ((Fin m → ZMod q) × (Fin m → ZMod q)))
    (fun p ↦ (B + p.1, C + p.2, fun k ↦ p.1 k * p.2 k))

/-- Explicit Boolean distinguishing test run by Alice on $(\hat{B}, \hat{C}, P)$:
checks whether $\hat{B}_0 \cdot \hat{C}_0 = P_0$. -/
def aliceShortcutTest {q m : ℕ} [NeZero m]
    (v : (Fin m → ZMod q) × (Fin m → ZMod q) × (Fin m → ZMod q)) : Bool :=
  decide (v.1 0 * v.2.1 0 = v.2.2 0)

/-- **Quantitative Privacy Leakage of the Section 3.2.2 Shortcut** (`main.tex:441`):
for every $q \ge 2$ and every dimension $m \ge 1$, comparing `(B, C) = (0, 0)` with
`(B, C) = (0, e₀)` (both having ideal scalar product `0` when `A = 0`), Alice's test
`aliceShortcutTest` accepts with probability `1` on `(0, 0)` and probability `1 / q` on
`(0, e₀)`, yielding a probability gap `1 - 1 / q ≥ 1 / 2`. -/
theorem sharedMaskProduct_distinguishing_gap (q m : ℕ) [NeZero q] [NeZero m] (hq : 2 ≤ q) :
    let e0 : Fin m → ZMod q := fun k ↦ if k = 0 then 1 else 0
    mapPMF (aliceShortcutViewDist q m 0 0) aliceShortcutTest true = 1 ∧
      mapPMF (aliceShortcutViewDist q m 0 e0) aliceShortcutTest true = (q : ℝ≥0∞)⁻¹ ∧
      aliceShortcutViewDist q m 0 0 ≠ aliceShortcutViewDist q m 0 e0 := by
  dsimp only
  let e0 : Fin m → ZMod q := fun k ↦ if k = 0 then 1 else 0
  have h0 : mapPMF (aliceShortcutViewDist q m 0 0) aliceShortcutTest true = 1 := by
    rw [aliceShortcutViewDist, mapPMF_comp]
    have hfn :
        (aliceShortcutTest ∘ fun p : (Fin m → ZMod q) × (Fin m → ZMod q) ↦
            (0 + p.1, 0 + p.2, fun k ↦ p.1 k * p.2 k)) = fun _ ↦ true := by
      funext p
      simp [aliceShortcutTest]
    rw [hfn, mapPMF_const, PMF.pure_apply]
    simp
  have h1 : mapPMF (aliceShortcutViewDist q m 0 e0) aliceShortcutTest true = (q : ℝ≥0∞)⁻¹ := by
    rw [aliceShortcutViewDist, mapPMF_comp, mapPMF_apply, tsum_fintype]
    have hcond :
        ∀ p : (Fin m → ZMod q) × (Fin m → ZMod q),
          aliceShortcutTest (0 + p.1, e0 + p.2, fun k ↦ p.1 k * p.2 k) = decide (p.1 0 = 0) := by
      intro p
      simp only [aliceShortcutTest, Pi.add_apply, e0, ↓reduceIte]
      congr 1
      refine propext ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
      have h' : p.1 0 * 1 + p.1 0 * p.2 0 = p.1 0 * p.2 0 := by simpa [mul_add] using h
      have h'' : p.1 0 + p.1 0 * p.2 0 = 0 + p.1 0 * p.2 0 := by
        simpa [mul_one, zero_add] using h'
      exact add_right_cancel h''
    simp only [Function.comp_def, hcond, uniformPMF_apply, eq_comm (a := true), decide_eq_true_eq,
      mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard :
        (Finset.univ.filter (fun p : (Fin m → ZMod q) × (Fin m → ZMod q) ↦ p.1 0 = 0)).card * q =
          Fintype.card ((Fin m → ZMod q) × (Fin m → ZMod q)) := by
      have hfib : ∀ a : ZMod q,
          (Finset.univ.filter
              (fun p : (Fin m → ZMod q) × (Fin m → ZMod q) ↦ p.1 0 = a)).card =
            (Finset.univ.filter
              (fun p : (Fin m → ZMod q) × (Fin m → ZMod q) ↦ p.1 0 = 0)).card := by
        intro a
        refine Finset.card_bij
          (fun p _ ↦ (fun k ↦ if k = 0 then 0 else p.1 k, p.2)) ?_ ?_ ?_
        · intro p _; simp
        · intro p₁ h1' p₂ h2' hEq
          have ha1 : p₁.1 0 = a := (Finset.mem_filter.mp h1').2
          have ha2 : p₂.1 0 = a := (Finset.mem_filter.mp h2').2
          rcases p₁ with ⟨Rb1, Rc1⟩; rcases p₂ with ⟨Rb2, Rc2⟩
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨hRb, rfl⟩
          refine Prod.ext (funext fun k ↦ ?_) rfl
          by_cases hk : k = 0
          · subst hk; exact ha1.trans ha2.symm
          · simpa [hk] using congrFun hRb k
        · intro p hp
          have h0' : p.1 0 = 0 := (Finset.mem_filter.mp hp).2
          refine ⟨(fun k ↦ if k = 0 then a else p.1 k, p.2), by simp, ?_⟩
          rcases p with ⟨Rb, Rc⟩
          refine Prod.ext (funext fun k ↦ ?_) rfl
          by_cases hk : k = 0
          · subst hk; simpa using h0'.symm
          · simp [hk]
      have htot :
          ∑ a : ZMod q,
              (Finset.univ.filter
                (fun p : (Fin m → ZMod q) × (Fin m → ZMod q) ↦ p.1 0 = a)).card =
            Fintype.card ((Fin m → ZMod q) × (Fin m → ZMod q)) := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        simp
      simp_rw [hfib] at htot
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm] at htot
      exact htot
    have hcast :
        ((Finset.univ.filter (fun p : (Fin m → ZMod q) × (Fin m → ZMod q) ↦
            p.1 0 = 0)).card : ℝ≥0∞) * (q : ℝ≥0∞) =
          (Fintype.card ((Fin m → ZMod q) × (Fin m → ZMod q)) : ℝ≥0∞) := by
      exact_mod_cast hcard
    have hne0 : (Fintype.card ((Fin m → ZMod q) × (Fin m → ZMod q)) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hf0 :
        ((Finset.univ.filter (fun p : (Fin m → ZMod q) × (Fin m → ZMod q) ↦
            p.1 0 = 0)).card : ℝ≥0∞) ≠ 0 := by
      intro hc
      have : (Fintype.card ((Fin m → ZMod q) × (Fin m → ZMod q)) : ℝ≥0∞) = 0 := by
        rw [← hcast, hc, zero_mul]
      exact hne0 this
    rw [← hcast, ENNReal.mul_inv (Or.inl hf0) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
      ENNReal.mul_inv_cancel hf0 (ENNReal.natCast_ne_top _), one_mul]
  refine ⟨h0, h1, ?_⟩
  intro hEq
  have h1eq : (1 : ℝ≥0∞) = (q : ℝ≥0∞)⁻¹ := by rw [← h0, hEq, h1]
  have hqne0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hq1 : (q : ℝ≥0∞) = 1 := by
    calc
      (q : ℝ≥0∞) = (q : ℝ≥0∞) * 1 := (mul_one _).symm
      _ = (q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by rw [h1eq]
      _ = 1 := ENNReal.mul_inv_cancel hqne0 hqtop
  have hqnat : q = 1 := by exact_mod_cast hq1
  omega

/-- **Unique Binary Bit Recovery under the Section 3.2.2 Shortcut** (`main.tex:208, 441`):
over any commutative ring `R`, for binary inputs $b_1, c_1, b_2, c_2 \in \{0, 1\}$, whenever
$\hat{b}, \hat{c} \notin \{0, 1\}$, $\hat{b} \neq \hat{c}$, and $\hat{b} + \hat{c} \neq 1$,
Alice's observation $(\hat{b}, \hat{c}, R_b R_c)$ uniquely determines both private bits
$(b, c) \in \{0, 1\}^2$. -/
theorem sharedMaskProduct_binary_unique_recovery {R : Type*} [CommRing R]
    {bhat chat b₁ c₁ b₂ c₂ : R}
    (hb₁ : b₁ = 0 ∨ b₁ = 1) (hc₁ : c₁ = 0 ∨ c₁ = 1)
    (hb₂ : b₂ = 0 ∨ b₂ = 1) (hc₂ : c₂ = 0 ∨ c₂ = 1)
    (hbhat0 : bhat ≠ 0) (hbhat1 : bhat ≠ 1) (hchat0 : chat ≠ 0) (hchat1 : chat ≠ 1)
    (hne : bhat ≠ chat) (hsum : bhat + chat ≠ 1)
    (heq : (bhat - b₁) * (chat - c₁) = (bhat - b₂) * (chat - c₂)) :
    b₁ = b₂ ∧ c₁ = c₂ := by
  rcases hb₁ with rfl | rfl <;> rcases hc₁ with rfl | rfl <;>
    rcases hb₂ with rfl | rfl <;> rcases hc₂ with rfl | rfl
  all_goals try exact ⟨rfl, rfl⟩
  · exact absurd (by linear_combination heq : bhat = 0) hbhat0
  · exact absurd (by linear_combination heq : chat = 0) hchat0
  · exact absurd (by linear_combination heq : bhat + chat = 1) hsum
  · exact absurd (by linear_combination -heq : bhat = 0) hbhat0
  · exact absurd (by linear_combination -heq : bhat = chat) hne
  · exact absurd (by linear_combination heq : chat = 1) hchat1
  · exact absurd (by linear_combination -heq : chat = 0) hchat0
  · exact absurd (by linear_combination heq : bhat = chat) hne
  · exact absurd (by linear_combination heq : bhat = 1) hbhat1
  · exact absurd (by linear_combination -heq : bhat + chat = 1) hsum
  · exact absurd (by linear_combination -heq : chat = 1) hchat1
  · exact absurd (by linear_combination -heq : bhat = 1) hbhat1

/-- Instantiation on Appendix B (`main.tex:516–573`): under the Section 3.2.2 shortcut,
giving $\mathbf{R}_b \cdot \mathbf{R}_c$ to Alice uniquely determines Bob's and Claire's
private bits at coordinates $0$ (`(0, 1)`) and $2$ (`(1, 1)`), and at coordinate $1$
(where $\hat{B}_1 = 1 + 356 = 357 = 0 + 357 = \hat{C}_1$) narrows $(b, c) \in \{0, 1\}^2$
to $\{(1, 0), (0, 1)\}$, ruling out $(0, 0)$ and $(1, 1)$. -/
theorem appendixB_shortcut_leaks_bits :
    (∀ b c : ℤ, (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      ((appendixBData 1 0 + appendixBMasks 1 0) - b) *
          ((appendixBData 2 0 + appendixBMasks 2 0) - c) =
        appendixBMasks 1 0 * appendixBMasks 2 0 →
      b = appendixBData 1 0 ∧ c = appendixBData 2 0) ∧
    (∀ b c : ℤ, (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      ((appendixBData 1 1 + appendixBMasks 1 1) - b) *
          ((appendixBData 2 1 + appendixBMasks 2 1) - c) =
        appendixBMasks 1 1 * appendixBMasks 2 1 →
      (b = 1 ∧ c = 0) ∨ (b = 0 ∧ c = 1)) ∧
    (∀ b c : ℤ, (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) →
      ((appendixBData 1 2 + appendixBMasks 1 2) - b) *
          ((appendixBData 2 2 + appendixBMasks 2 2) - c) =
        appendixBMasks 1 2 * appendixBMasks 2 2 →
      b = appendixBData 1 2 ∧ c = appendixBData 2 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b c hb hc heq
    rw [appendixBData_eq] at heq ⊢
    rw [appendixBMasks_eq] at heq
    exact sharedMaskProduct_binary_unique_recovery
      (bhat := (0 : ℤ) + 274) (chat := (1 : ℤ) + 341)
      (b₁ := b) (c₁ := c) (b₂ := 0) (c₂ := 1)
      hb hc (Or.inl rfl) (Or.inr rfl)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using heq)
  · intro b c hb hc heq
    rw [appendixBData_eq, appendixBMasks_eq] at heq
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exfalso; norm_num at heq
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; norm_num at heq
  · intro b c hb hc heq
    rw [appendixBData_eq] at heq ⊢
    rw [appendixBMasks_eq] at heq
    exact sharedMaskProduct_binary_unique_recovery
      (bhat := (1 : ℤ) + 180) (chat := (1 : ℤ) + 69)
      (b₁ := b) (c₁ := c) (b₂ := 1) (c₂ := 1)
      hb hc (Or.inr rfl) (Or.inr rfl)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using heq)

/-- Non-degenerate witness ($q = 5$, $m = 2$, $\mathbb{Z}/5\mathbb{Z}$) instantiating both
the privacy failure of the clear-output $3$-party protocol (`threePartyClear_not_simulatable`)
and perfect single-party simulatability of the secret-shared repair. -/
theorem threePartyPrivacy_witness :
    (¬ ∃ S : (Fin 2 → ZMod 5) → ZMod 5 → PMF (ThreePartyClearClaireView 5 2),
      ∀ A B C : Fin 2 → ZMod 5,
        S C (multiScalarProduct ![A, B, C]) =
          mapPMF (threePartyClearExecDist 5 2 A B C) (fun r ↦ r.2.2.1)) ∧
    (∀ A B C : Fin 2 → ZMod 5,
      mapPMF (threePartySharedClaireSim 5 2 C) (fun vC ↦ (vC, multiScalarProduct ![A, B, C])) =
        mapPMF (threePartySharedExecDist 5 2 A B C) (fun r ↦ (r.2.2.1, r.2.2.2))) := by
  refine ⟨threePartyClear_not_simulatable 5 2 (by omega), ?_⟩
  intro A B C
  exact threePartyShared_claire_simulatable 5 2 A B C

end Papers.arxiv_2112_09436
