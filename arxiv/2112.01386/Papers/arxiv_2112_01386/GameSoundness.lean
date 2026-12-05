module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Chailloux, Yann Barsamian,
   "Relativistic zero-knowledge protocol for NP over the internet unconditionally secure against
   quantum adversaries", arXiv:2112.01386, https://arxiv.org/abs/2112.01386. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import CslibFrontier.Foundations.Quantum.Algebra.Measurement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2112_01386.ConsecutiveMeasurements
public import Papers.arxiv_2112_01386.Defs
public import Papers.arxiv_2112_01386.ZeroKnowledge
import CslibFrontier.Computability.PCP.TwoProverGame.Naimark
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.POVM.Density
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Soundness of `G^{\mathrm{rel}}_{\mathrm{Stern}}` and Theorem 1

This module formalizes the quantum soundness proof of the 1-round relativistic zero-knowledge
protocol (`Section 3`, `Appendix C`, `main.tex:602-606`, `776-875`) from `arXiv:2112.01386`:

* Winning-set cardinality bounds `|W₁| ≤ 2^{2n}`, `|W₂| ≤ n! · 2^{2n}`, `|W₃| ≤ n! · 2^{2n}`
  (`main.tex:815-816`).
* `Lemma (Eq. C3)` (`main.tex:858-875`): on a No instance, Bob's average consecutive-measurement
  success probability over Alice's transcript `(B, Y)` is at most `1 / Q`, proved unconditionally
  via the quantum no-signaling identity (`partialTraceLeft`) and 3-special soundness
  (`Proposition 1`).
* `Theorem 3` (`main.tex:800-802`): for any No instance of `SD(n, k, w)`,
  the entangled value `ω*(G^{\mathrm{rel}}_{\mathrm{Stern}})` over all finite-dimensional quantum
  strategies (`Cslib.PCP.TwoProverGame.quantumValue`) satisfies
  `ω*(G^{\mathrm{rel}}_{\mathrm{Stern}}) ≤ 2 / 3 + (n! · 2^{4n} / Q)^{1/4}`.
* Sharpness (`main.tex:793`): `2 / 3 ≤ ω*(G^{\mathrm{rel}}_{\mathrm{Stern}})` whenever `w ≤ n`.
* `Theorem 1` (`main.tex:602-606`): packages perfect completeness, perfect zero-knowledge, and
  quantum soundness `2 / 3 + (n! · 2^{4n} / Q)^{1/4}` (together with the `Q ≥ 10^{12} n! 2^{4n}`
  corollary giving soundness `2 / 3 + 0.001`).

## Main definitions

* `Papers.arxiv_2112_01386.winningBobSet`: the winning answer set `W_c(B, Y)` (`main.tex:813`).
* `Papers.arxiv_2112_01386.unnormBobState`: Bob's unnormalized conditional post-measurement
  state `Tr_A((P^B_Y ⊗ I) |ψ⟩⟨ψ|)` (`main.tex:813`).
* `Papers.arxiv_2112_01386.avgConsecutiveSuccess`: `𝔼_{B, Y}[E^{B, Y}]` (`main.tex:825-836`).

## Main results

* `Papers.arxiv_2112_01386.card_winningBobSet_c1_le`, `card_winningBobSet_c2_le`,
  `card_winningBobSet_c3_le`, `card_winningBobSet_c1_mul_c2_le`: winning-set size bounds.
* `Papers.arxiv_2112_01386.lemma_eq_C3`: `𝔼_{B, Y}[E^{B, Y}] ≤ 1 / Q` (`main.tex:858-875`).
* `Papers.arxiv_2112_01386.theorem_GRS`: `Theorem 3` (`main.tex:800-802`).
* `Papers.arxiv_2112_01386.two_thirds_le_sternRelGame_quantumValue`: classical tightness `≥ 2/3`.
* `Papers.arxiv_2112_01386.theorem_one`, `theorem_one_concrete_Q`:
  `Theorem 1` (`main.tex:602-606`).
-/

public section

namespace Papers.arxiv_2112_01386

open Matrix Finset Cslib.Quantum Cslib.PCP
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Winning Answer Sets and Cardinality Bounds (`main.tex:813-817`) -/

section WinningSets

variable {n k : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The set `W_c(B, Y)` of winning Bob outputs for fixed Alice input/output `(B, Y)` and
Bob challenge `c` (`main.tex:813`). -/
noncomputable def winningBobSet
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (B Y : Fin 3 → F) (c : Challenge) : Finset (BobAnswer F) := by
  classical
  exact Finset.univ.filter fun az ↦ sternRelAccepts H s w enc₁ encVec B c Y az

theorem mem_winningBobSet
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {enc₁ : SternFirstVal n k ↪ F} {encVec : (Fin n → ZMod 2) ↪ F}
    {B Y : Fin 3 → F} {c : Challenge} {az : BobAnswer F} :
    az ∈ winningBobSet H s w enc₁ encVec B Y c ↔
      sternRelAccepts H s w enc₁ encVec B c Y az := by
  classical
  simp only [winningBobSet, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_zmod2_vec (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]

/-- Cardinality bound `|W₁| ≤ 2^{2n}` (`main.tex:816`). -/
theorem card_winningBobSet_c1_le
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (B Y : Fin 3 → F) :
    (winningBobSet H s w enc₁ encVec B Y .c1).card ≤ 2 ^ (2 * n) := by
  classical
  let f : (Fin n → ZMod 2) × (Fin n → ZMod 2) → BobAnswer F := fun p ↦
    ⟨Y 1 - encVec p.1 * B 1, encVec p.1, Y 2 - encVec p.2 * B 2, encVec p.2⟩
  have hsub : winningBobSet H s w enc₁ encVec B Y .c1 ⊆ Finset.univ.image f := by
    intro az haz
    rw [mem_winningBobSet, sternRelAccepts_c1_iff] at haz
    obtain ⟨hc1, hc2, z₂, z₃, hz₂, hz₃, _⟩ := haz
    rw [Finset.mem_image]
    refine ⟨(z₂, z₃), Finset.mem_univ _, ?_⟩
    ext
    · simpa only [f, hz₂] using (fqCommit_eq_iff.mp hc1).symm
    · exact hz₂
    · simpa only [f, hz₃] using (fqCommit_eq_iff.mp hc2).symm
    · exact hz₃
  calc (winningBobSet H s w enc₁ encVec B Y .c1).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))).card := Finset.card_image_le
    _ = 2 ^ n * 2 ^ n := by rw [Finset.card_univ, Fintype.card_prod, card_zmod2_vec]
    _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]

/-- Cardinality bound `|W₂| ≤ n! · 2^{2n}` (`main.tex:816`). -/
theorem card_winningBobSet_c2_le
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (B Y : Fin 3 → F) :
    (winningBobSet H s w enc₁ encVec B Y .c2).card ≤ n.factorial * 2 ^ (2 * n) := by
  classical
  let f : SternFirstVal n k × (Fin n → ZMod 2) → BobAnswer F := fun p ↦
    ⟨Y 0 - enc₁ p.1 * B 0, enc₁ p.1, Y 2 - encVec p.2 * B 2, encVec p.2⟩
  have hsub : winningBobSet H s w enc₁ encVec B Y .c2 ⊆ Finset.univ.image f := by
    intro az haz
    rw [mem_winningBobSet, sternRelAccepts_c2_iff] at haz
    obtain ⟨hc1, hc2, z₁, z₃, hz₁, hz₃, _⟩ := haz
    rw [Finset.mem_image]
    refine ⟨(z₁, z₃), Finset.mem_univ _, ?_⟩
    ext
    · simpa only [f, hz₁] using (fqCommit_eq_iff.mp hc1).symm
    · exact hz₁
    · simpa only [f, hz₃] using (fqCommit_eq_iff.mp hc2).symm
    · exact hz₃
  calc (winningBobSet H s w enc₁ encVec B Y .c2).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (SternFirstVal n k × (Fin n → ZMod 2))).card := Finset.card_image_le
    _ = Fintype.card (SternFirstVal n k) * 2 ^ n := by
          rw [Finset.card_univ, Fintype.card_prod, card_zmod2_vec]
    _ ≤ (n.factorial * 2 ^ n) * 2 ^ n := Nat.mul_le_mul_right _ (card_sternFirstVal_le n k)
    _ = n.factorial * 2 ^ (2 * n) := by rw [mul_assoc, ← pow_add, two_mul]

/-- Cardinality bound `|W₃| ≤ n! · 2^{2n}` (`main.tex:816`). -/
theorem card_winningBobSet_c3_le
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (B Y : Fin 3 → F) :
    (winningBobSet H s w enc₁ encVec B Y .c3).card ≤ n.factorial * 2 ^ (2 * n) := by
  classical
  let f : SternFirstVal n k × (Fin n → ZMod 2) → BobAnswer F := fun p ↦
    ⟨Y 0 - enc₁ p.1 * B 0, enc₁ p.1, Y 1 - encVec p.2 * B 1, encVec p.2⟩
  have hsub : winningBobSet H s w enc₁ encVec B Y .c3 ⊆ Finset.univ.image f := by
    intro az haz
    rw [mem_winningBobSet, sternRelAccepts_c3_iff] at haz
    obtain ⟨hc1, hc2, z₁, z₂, hz₁, hz₂, _⟩ := haz
    rw [Finset.mem_image]
    refine ⟨(z₁, z₂), Finset.mem_univ _, ?_⟩
    ext
    · simpa only [f, hz₁] using (fqCommit_eq_iff.mp hc1).symm
    · exact hz₁
    · simpa only [f, hz₂] using (fqCommit_eq_iff.mp hc2).symm
    · exact hz₂
  calc (winningBobSet H s w enc₁ encVec B Y .c3).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (SternFirstVal n k × (Fin n → ZMod 2))).card := Finset.card_image_le
    _ = Fintype.card (SternFirstVal n k) * 2 ^ n := by
          rw [Finset.card_univ, Fintype.card_prod, card_zmod2_vec]
    _ ≤ (n.factorial * 2 ^ n) * 2 ^ n := Nat.mul_le_mul_right _ (card_sternFirstVal_le n k)
    _ = n.factorial * 2 ^ (2 * n) := by rw [mul_assoc, ← pow_add, two_mul]

/-- Combined cardinality bound `|W₁| · |W₂| ≤ n! · 2^{4n}` (`main.tex:846`). -/
theorem card_winningBobSet_c1_mul_c2_le
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (B Y : Fin 3 → F) :
    (winningBobSet H s w enc₁ encVec B Y .c1).card *
        (winningBobSet H s w enc₁ encVec B Y .c2).card ≤
      n.factorial * 2 ^ (4 * n) := by
  have h1 := card_winningBobSet_c1_le H s w enc₁ encVec B Y
  have h2 := card_winningBobSet_c2_le H s w enc₁ encVec B Y
  calc (winningBobSet H s w enc₁ encVec B Y .c1).card *
        (winningBobSet H s w enc₁ encVec B Y .c2).card
      ≤ 2 ^ (2 * n) * (n.factorial * 2 ^ (2 * n)) := Nat.mul_le_mul h1 h2
    _ = n.factorial * (2 ^ (2 * n) * 2 ^ (2 * n)) := by ring
    _ = n.factorial * 2 ^ (4 * n) := by rw [← pow_add, show 2 * n + 2 * n = 4 * n by omega]

end WinningSets

/-! ### Conditional Bob States, No-Signaling, and `Lemma (Eq. C3)` (`main.tex:858-875`) -/

section QuantumNoSignaling

/-- Bob's unnormalized conditional post-measurement state `Tr_A((E^x_a ⊗ I) |ψ⟩⟨ψ|)` given
Alice's question `x` and outcome `a` (`main.tex:813`). -/
noncomputable def unnormBobState {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (x : X) (a : A) : Matrix κ κ ℂ :=
  partialTraceLeft (((S.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ)) * pureState S.state)

/-- Trace pairing of a Bob operator with `partialTraceLeft`. -/
private theorem trace_mul_partialTraceLeft {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix κ κ ℂ) (A : Matrix (ι × κ) (ι × κ) ℂ) :
    (M * partialTraceLeft A).trace = (((1 : Matrix ι ι ℂ) ⊗ₖ M) * A).trace := by
  calc (M * partialTraceLeft A).trace
      = ∑ k : κ, ∑ l : κ, ∑ i : ι, M k l * A (i, l) (i, k) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft_apply,
            Finset.mul_sum]
    _ = ∑ i : ι, ∑ k : κ, ∑ l : κ, M k l * A (i, l) (i, k) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : ι, ∑ k : κ, ∑ j : ι, ∑ l : κ,
          (if i = j then (1 : ℂ) else 0) * M k l * A (j, l) (i, k) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun l _ ↦ by
            simp [hji.symm]) (by simp)]
          refine Finset.sum_congr rfl fun l _ ↦ by simp
    _ = (((1 : Matrix ι ι ℂ) ⊗ₖ M) * A).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
            kroneckerMap_apply, Matrix.one_apply]

/-- **No-signaling**: summing Bob's unnormalized conditional state over Alice's outcomes `a`
yields Bob's reduced state `Tr_A(|ψ⟩⟨ψ|)`, independent of Alice's input `x` (`main.tex:874`). -/
theorem sum_unnormBobState {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (x : X) :
    ∑ a : A, unnormBobState S x a = partialTraceLeft (pureState S.state) := by
  simp only [unnormBobState, ← partialTraceLeft_sum, ← Finset.sum_mul]
  have hsum : ∑ a : A, ((S.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ)) = 1 := by
    calc ∑ a : A, ((S.alice x).effect a ⊗ₖ (1 : Matrix κ κ ℂ))
        = (∑ a : A, (S.alice x).effect a) ⊗ₖ (1 : Matrix κ κ ℂ) := by
            ext ⟨i, k⟩ ⟨j, l⟩
            simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
      _ = 1 := by rw [(S.alice x).sum_effect, Matrix.one_kronecker_one]
  rw [hsum, Matrix.one_mul]

/-- Bob's unnormalized conditional state is positive semidefinite when Alice's measurement is
projective. -/
theorem posSemidef_unnormBobState {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (x : X) (a : A)
    (hProj : (S.alice x).toMeasurement.IsProjective) :
    (unnormBobState S x a).PosSemidef := by
  set E := (S.alice x).effect a
  have hEE : E * E = E := hProj a
  have hEH : Eᴴ = E := ((S.alice x).posSemidef a).isHermitian.eq
  have heq :
      unnormBobState S x a =
        partialTraceLeft ((E ⊗ₖ (1 : Matrix κ κ ℂ)) * pureState S.state *
          (E ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) := by
    rw [Matrix.mul_assoc, partialTraceLeft_kronecker_one_mul, conjTranspose_kronecker,
      conjTranspose_one, hEH, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE, Matrix.mul_one,
      ← partialTraceLeft_kronecker_one_mul]
    rfl
  rw [heq]
  exact posSemidef_partialTraceLeft ((posSemidef_pureState S.state).mul_mul_conjTranspose_same _)

/-- Joint Born probability expressed via `unnormBobState`. -/
theorem trace_mul_unnormBobState {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (x : X) (a : A) (M : Matrix κ κ ℂ) :
    (M * unnormBobState S x a).trace =
      star S.state.ofLp ⬝ᵥ ((((S.alice x).effect a) ⊗ₖ M) *ᵥ S.state.ofLp) := by
  rw [unnormBobState, trace_mul_partialTraceLeft, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  have hp : pureState S.state = Matrix.vecMulVec S.state.ofLp (star S.state.ofLp) := by
    ext p q; exact pureState_apply S.state p q
  rw [hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem trace_bob_mul_unnormBobState_re {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (x : X) (y : Y) (a : A) (b : B) :
    ((S.bob y).effect b * unnormBobState S x a).trace.re = S.prob x y a b := by
  rw [trace_mul_unnormBobState, QuantumStrategy.prob_eq]

/-- A projective POVM yields an `IsOrthProjFamily` of matrices. -/
theorem povm_isOrthProjFamily {A κ : Type*} [Fintype A] [Fintype κ] [DecidableEq κ]
    (M : POVM A κ) (hProj : M.toMeasurement.IsProjective) :
    IsOrthProjFamily M.effect := by
  classical
  rw [isOrthProjFamily_iff]
  refine ⟨fun a ↦ isOrthProjMatrix_iff.mpr ⟨(M.posSemidef a).isHermitian, hProj a⟩,
    fun a b hab ↦ ?_⟩
  have hHa : (M.effect a)ᴴ = M.effect a := (M.posSemidef a).isHermitian.eq
  have hHb : (M.effect b)ᴴ = M.effect b := (M.posSemidef b).isHermitian.eq
  have hIa : M.effect a * M.effect a = M.effect a := hProj a
  have hIb : M.effect b * M.effect b = M.effect b := hProj b
  have hrem_eq : 1 - M.effect a - M.effect b =
      ∑ c ∈ (Finset.univ.erase a).erase b, M.effect c := by
    have ha_mem : a ∈ (Finset.univ : Finset A) := Finset.mem_univ a
    have hb_mem : b ∈ (Finset.univ : Finset A).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have h1 := Finset.add_sum_erase Finset.univ M.effect ha_mem
    have h2 := Finset.add_sum_erase (Finset.univ.erase a) M.effect hb_mem
    rw [M.sum_effect] at h1
    rw [← h2] at h1
    have h3 : 1 - M.effect a - M.effect b =
        (M.effect a + (M.effect b + ∑ c ∈ (Finset.univ.erase a).erase b, M.effect c)) -
          M.effect a - M.effect b := by rw [h1]
    rw [h3]
    abel
  have hrem_psd : (1 - M.effect a - M.effect b).PosSemidef := by
    rw [hrem_eq]
    exact Finset.sum_induction M.effect Matrix.PosSemidef (fun _ _ hx hy ↦ hx.add hy)
      Matrix.PosSemidef.zero fun c _ ↦ M.posSemidef c
  have hconj_psd : (M.effect a * (1 - M.effect a - M.effect b) * M.effect a).PosSemidef := by
    have h := hrem_psd.mul_mul_conjTranspose_same (M.effect a)
    rwa [hHa] at h
  have hneg_eq : M.effect a * (1 - M.effect a - M.effect b) * M.effect a =
      -(M.effect a * M.effect b * M.effect a) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hIa]
    abel
  set B : Matrix κ κ ℂ := M.effect b * M.effect a
  have hBtB_eq : Bᴴ * B = M.effect a * M.effect b * M.effect a := by
    simp only [B, Matrix.conjTranspose_mul, hHa, hHb, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (M.effect b), hIb]
  have htr_le : (Bᴴ * B).trace.re ≤ 0 := by
    rw [hneg_eq, ← hBtB_eq] at hconj_psd
    have hnn := (Complex.nonneg_iff.mp hconj_psd.trace_nonneg).1
    rw [Matrix.trace_neg, Complex.neg_re] at hnn
    linarith
  have htr_eq : (Bᴴ * B).trace.re = ∑ j : κ, ∑ i : κ, ‖B i j‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum0 : ∑ j : κ, ∑ i : κ, ‖B i j‖ ^ 2 = 0 :=
    le_antisymm (htr_eq ▸ htr_le)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB0 : B = 0 := by
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j (Finset.mem_univ j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hj i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hB0H := congrArg Matrix.conjTranspose hB0
  rw [Matrix.conjTranspose_zero] at hB0H
  simpa only [B, Matrix.conjTranspose_mul, hHa, hHb] using hB0H

/-- Restriction of an `IsOrthProjFamily` to a finite subset `W` remains an `IsOrthProjFamily`. -/
theorem isOrthProjFamily_restrict {A κ : Type*} [Fintype κ] {P : A → Matrix κ κ ℂ}
    (hP : IsOrthProjFamily P) (W : Finset A) :
    IsOrthProjFamily (fun a : W ↦ P a.1) := by
  rw [isOrthProjFamily_iff] at hP ⊢
  exact ⟨fun a ↦ hP.1 a.1, fun a b hab ↦ hP.2 a.1 b.1 (fun heq ↦ hab (Subtype.ext heq))⟩

/-- Average consecutive-measurement success probability `𝔼_{B, Y}[E^{B, Y}]`
(`main.tex:825-836`). -/
noncomputable def avgConsecutiveSuccess {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (S : QuantumStrategy (Fin 3 → F) Challenge (Fin 3 → F) (BobAnswer F) ι κ) : ℝ :=
  (Fintype.card F : ℝ)⁻¹ ^ 3 * ∑ B : Fin 3 → F, ∑ Y : Fin 3 → F,
    consecutiveSuccess
      (fun az : winningBobSet H s w enc₁ encVec B Y .c1 ↦ (S.bob .c1).effect az.1)
      (fun az : winningBobSet H s w enc₁ encVec B Y .c2 ↦ (S.bob .c2).effect az.1)
      (fun az : winningBobSet H s w enc₁ encVec B Y .c3 ↦ (S.bob .c3).effect az.1)
      (unnormBobState S B Y)

private theorem card_fin3_coord_eq {F : Type*} [Fintype F] [DecidableEq F]
    (idx : Fin 3) (bHat : F) :
    (Finset.univ.filter fun B : Fin 3 → F ↦ B idx = bHat).card = Fintype.card F ^ 2 := by
  have hbij :
      (Finset.univ.filter fun B : Fin 3 → F ↦ B idx = bHat).card =
        (Finset.univ : Finset (F × F)).card := by
    fin_cases idx
    · refine Finset.card_bij (fun B _ ↦ (B 1, B 2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro B₁ hB₁ B₂ hB₂ h
        have h0₁ : B₁ 0 = bHat := (Finset.mem_filter.mp hB₁).2
        have h0₂ : B₂ 0 = bHat := (Finset.mem_filter.mp hB₂).2
        funext i; fin_cases i
        · exact h0₁.trans h0₂.symm
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      · intro ⟨x, y⟩ _
        refine ⟨![bHat, x, y], Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · refine Finset.card_bij (fun B _ ↦ (B 0, B 2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro B₁ hB₁ B₂ hB₂ h
        have h1₁ : B₁ 1 = bHat := (Finset.mem_filter.mp hB₁).2
        have h1₂ : B₂ 1 = bHat := (Finset.mem_filter.mp hB₂).2
        funext i; fin_cases i
        · exact congrArg Prod.fst h
        · exact h1₁.trans h1₂.symm
        · exact congrArg Prod.snd h
      · intro ⟨x, y⟩ _
        refine ⟨![x, bHat, y], Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · refine Finset.card_bij (fun B _ ↦ (B 0, B 1)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro B₁ hB₁ B₂ hB₂ h
        have h2₁ : B₁ 2 = bHat := (Finset.mem_filter.mp hB₁).2
        have h2₂ : B₂ 2 = bHat := (Finset.mem_filter.mp hB₂).2
        funext i; fin_cases i
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
        · exact h2₁.trans h2₂.symm
      · intro ⟨x, y⟩ _
        refine ⟨![x, y, bHat], Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_prod, sq]

private theorem consecutiveSuccess_restrict_eq {α κ : Type*} [Fintype κ]
    (P₁ P₂ P₃ : α → Matrix κ κ ℂ) (W₁ W₂ W₃ : Finset α)
    [i1 : Fintype W₁] [i2 : Fintype W₂] [i3 : Fintype W₃] (σ : Matrix κ κ ℂ) :
    consecutiveSuccess (fun a : W₁ ↦ P₁ a.1) (fun a : W₂ ↦ P₂ a.1) (fun a : W₃ ↦ P₃ a.1) σ =
      (1 / 2 : ℝ) *
        ((∑ s₃ ∈ W₃, ∑ s₂ ∈ W₂, ∑ s₁ ∈ W₁,
            (P₃ s₃ * P₂ s₂ * P₁ s₁ * σ * P₁ s₁ * P₂ s₂).trace.re) +
         (∑ s₃ ∈ W₃, ∑ s₂ ∈ W₂, ∑ s₁ ∈ W₁,
            (P₃ s₃ * P₁ s₁ * P₂ s₂ * σ * P₂ s₂ * P₁ s₁).trace.re)) := by
  cases Subsingleton.elim i1 (Finset.Subtype.fintype W₁)
  cases Subsingleton.elim i2 (Finset.Subtype.fintype W₂)
  cases Subsingleton.elim i3 (Finset.Subtype.fintype W₃)
  have h1 (g : α → α → α → ℝ) :
      (∑ s₃ : W₃, ∑ s₂ : W₂, ∑ s₁ : W₁, g s₃.1 s₂.1 s₁.1) =
        ∑ s₃ ∈ W₃, ∑ s₂ ∈ W₂, ∑ s₁ ∈ W₁, g s₃ s₂ s₁ := by
    calc (∑ s₃ : W₃, ∑ s₂ : W₂, ∑ s₁ : W₁, g s₃.1 s₂.1 s₁.1)
        = ∑ s₃ : W₃, ∑ s₂ : W₂, ∑ s₁ ∈ W₁, g s₃.1 s₂.1 s₁ :=
          Finset.sum_congr rfl fun s₃ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦
            Finset.sum_coe_sort W₁ (fun s₁ ↦ g s₃.1 s₂.1 s₁)
      _ = ∑ s₃ : W₃, ∑ s₂ ∈ W₂, ∑ s₁ ∈ W₁, g s₃.1 s₂ s₁ :=
          Finset.sum_congr rfl fun s₃ _ ↦
            Finset.sum_coe_sort W₂ (fun s₂ ↦ ∑ s₁ ∈ W₁, g s₃.1 s₂ s₁)
      _ = ∑ s₃ ∈ W₃, ∑ s₂ ∈ W₂, ∑ s₁ ∈ W₁, g s₃ s₂ s₁ :=
          Finset.sum_coe_sort W₃ (fun s₃ ↦ ∑ s₂ ∈ W₂, ∑ s₁ ∈ W₁, g s₃ s₂ s₁)
  rw [consecutiveSuccess_eq,
    h1 (fun s₃ s₂ s₁ ↦ (P₃ s₃ * P₂ s₂ * P₁ s₁ * σ * P₁ s₁ * P₂ s₂).trace.re),
    h1 (fun s₃ s₂ s₁ ↦ (P₃ s₃ * P₁ s₁ * P₂ s₂ * σ * P₂ s₂ * P₁ s₁).trace.re)]

/-- **Lemma (Equation (C3))** (`main.tex:858-875`): on a No instance of `SD(n, k, w)`, for any
projective quantum strategy `S`, the average probability `𝔼_{B, Y}[E^{B, Y}]` that Bob produces
three simultaneously winning outputs via consecutive measurements is at most `1 / Q`. -/
theorem lemma_eq_C3 {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    (hNo : IsSDNoInstance H s w)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (S : QuantumStrategy (Fin 3 → F) Challenge (Fin 3 → F) (BobAnswer F) ι κ)
    (hAlice : ∀ B, (S.alice B).toMeasurement.IsProjective)
    (hBob : ∀ c, (S.bob c).toMeasurement.IsProjective) :
    avgConsecutiveSuccess H s w enc₁ encVec S ≤ (Fintype.card F : ℝ)⁻¹ := by
  classical
  let Q1 (az : BobAnswer F) := (S.bob .c1).effect az
  let Q2 (az : BobAnswer F) := (S.bob .c2).effect az
  let Q3 (az : BobAnswer F) := (S.bob .c3).effect az
  let M (az₁ az₂ az₃ : BobAnswer F) : Matrix κ κ ℂ :=
    (1 / 2 : ℂ) •
      (Q1 az₁ * Q2 az₂ * Q3 az₃ * Q2 az₂ * Q1 az₁ +
        Q2 az₂ * Q1 az₁ * Q3 az₃ * Q1 az₁ * Q2 az₂)
  have hM_psd (az₁ az₂ az₃ : BobAnswer F) : (M az₁ az₂ az₃).PosSemidef := by
    have h1 : (Q1 az₁ * Q2 az₂ * Q3 az₃ * Q2 az₂ * Q1 az₁).PosSemidef := by
      have hconj : (Q2 az₂ * Q1 az₁)ᴴ = Q1 az₁ * Q2 az₂ := by
        rw [Matrix.conjTranspose_mul, ((S.bob .c1).posSemidef az₁).isHermitian.eq,
          ((S.bob .c2).posSemidef az₂).isHermitian.eq]
      have hrew : Q1 az₁ * Q2 az₂ * Q3 az₃ * Q2 az₂ * Q1 az₁ =
          (Q2 az₂ * Q1 az₁)ᴴ * Q3 az₃ * (Q2 az₂ * Q1 az₁) := by
        rw [hconj]; simp only [Matrix.mul_assoc]
      rw [hrew]
      exact ((S.bob .c3).posSemidef az₃).conjTranspose_mul_mul_same _
    have h2 : (Q2 az₂ * Q1 az₁ * Q3 az₃ * Q1 az₁ * Q2 az₂).PosSemidef := by
      have hconj : (Q1 az₁ * Q2 az₂)ᴴ = Q2 az₂ * Q1 az₁ := by
        rw [Matrix.conjTranspose_mul, ((S.bob .c1).posSemidef az₁).isHermitian.eq,
          ((S.bob .c2).posSemidef az₂).isHermitian.eq]
      have hrew : Q2 az₂ * Q1 az₁ * Q3 az₃ * Q1 az₁ * Q2 az₂ =
          (Q1 az₁ * Q2 az₂)ᴴ * Q3 az₃ * (Q1 az₁ * Q2 az₂) := by
        rw [hconj]; simp only [Matrix.mul_assoc]
      rw [hrew]
      exact ((S.bob .c3).posSemidef az₃).conjTranspose_mul_mul_same _
    have hadd := h1.add h2
    have hsmul := hadd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hcast : ((1 / 2 : ℝ) •
        (Q1 az₁ * Q2 az₂ * Q3 az₃ * Q2 az₂ * Q1 az₁ +
          Q2 az₂ * Q1 az₁ * Q3 az₃ * Q1 az₁ * Q2 az₂)) = M az₁ az₂ az₃ := by
      ext i j; simp [M, Complex.real_smul]
    rwa [hcast] at hsmul
  have hM_trace (az₁ az₂ az₃ : BobAnswer F) (σ : Matrix κ κ ℂ) :
      (M az₁ az₂ az₃ * σ).trace.re =
        (1 / 2 : ℝ) *
          ((Q3 az₃ * Q2 az₂ * Q1 az₁ * σ * Q1 az₁ * Q2 az₂).trace.re +
            (Q3 az₃ * Q1 az₁ * Q2 az₂ * σ * Q2 az₂ * Q1 az₁).trace.re) := by
    have hcyc1 : (Q1 az₁ * Q2 az₂ * Q3 az₃ * Q2 az₂ * Q1 az₁ * σ).trace =
        (Q3 az₃ * Q2 az₂ * Q1 az₁ * σ * Q1 az₁ * Q2 az₂).trace := by
      calc (Q1 az₁ * Q2 az₂ * Q3 az₃ * Q2 az₂ * Q1 az₁ * σ).trace
          = ((Q1 az₁ * Q2 az₂) * (Q3 az₃ * Q2 az₂ * Q1 az₁ * σ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((Q3 az₃ * Q2 az₂ * Q1 az₁ * σ) * (Q1 az₁ * Q2 az₂)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Q3 az₃ * Q2 az₂ * Q1 az₁ * σ * Q1 az₁ * Q2 az₂).trace := by
              simp only [Matrix.mul_assoc]
    have hcyc2 : (Q2 az₂ * Q1 az₁ * Q3 az₃ * Q1 az₁ * Q2 az₂ * σ).trace =
        (Q3 az₃ * Q1 az₁ * Q2 az₂ * σ * Q2 az₂ * Q1 az₁).trace := by
      calc (Q2 az₂ * Q1 az₁ * Q3 az₃ * Q1 az₁ * Q2 az₂ * σ).trace
          = ((Q2 az₂ * Q1 az₁) * (Q3 az₃ * Q1 az₁ * Q2 az₂ * σ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((Q3 az₃ * Q1 az₁ * Q2 az₂ * σ) * (Q2 az₂ * Q1 az₁)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Q3 az₃ * Q1 az₁ * Q2 az₂ * σ * Q2 az₂ * Q1 az₁).trace := by
              simp only [Matrix.mul_assoc]
    simp only [M, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, hcyc1,
      hcyc2, smul_eq_mul]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, Complex.re_ofReal_mul, Complex.add_re]
  have hM_sum : ∑ az₁, ∑ az₂, ∑ az₃, M az₁ az₂ az₃ = 1 := by
    have hQ1_idem (az : BobAnswer F) : Q1 az * Q1 az = Q1 az := hBob .c1 az
    have hQ2_idem (az : BobAnswer F) : Q2 az * Q2 az = Q2 az := hBob .c2 az
    have hsum1 : ∑ az₁, ∑ az₂, ∑ az₃, Q1 az₁ * Q2 az₂ * Q3 az₃ * Q2 az₂ * Q1 az₁ = 1 := by
      calc ∑ az₁, ∑ az₂, ∑ az₃, Q1 az₁ * Q2 az₂ * Q3 az₃ * Q2 az₂ * Q1 az₁
          = ∑ az₁, ∑ az₂, Q1 az₁ * Q2 az₂ * (∑ az₃, Q3 az₃) * Q2 az₂ * Q1 az₁ := by
              refine Finset.sum_congr rfl fun az₁ _ ↦ Finset.sum_congr rfl fun az₂ _ ↦ ?_
              simp only [Matrix.mul_sum, Matrix.sum_mul]
        _ = ∑ az₁, ∑ az₂, Q1 az₁ * Q2 az₂ * Q1 az₁ := by
              refine Finset.sum_congr rfl fun az₁ _ ↦ Finset.sum_congr rfl fun az₂ _ ↦ ?_
              rw [(S.bob .c3).sum_effect, Matrix.mul_one, Matrix.mul_assoc (Q1 az₁), hQ2_idem az₂]
        _ = ∑ az₁, Q1 az₁ * (∑ az₂, Q2 az₂) * Q1 az₁ := by
              refine Finset.sum_congr rfl fun az₁ _ ↦ ?_
              simp only [Matrix.mul_sum, Matrix.sum_mul]
        _ = ∑ az₁, Q1 az₁ := by
              refine Finset.sum_congr rfl fun az₁ _ ↦ ?_
              rw [(S.bob .c2).sum_effect, Matrix.mul_one, hQ1_idem az₁]
        _ = 1 := (S.bob .c1).sum_effect
    have hsum2 : ∑ az₁, ∑ az₂, ∑ az₃, Q2 az₂ * Q1 az₁ * Q3 az₃ * Q1 az₁ * Q2 az₂ = 1 := by
      rw [Finset.sum_comm]
      calc ∑ az₂, ∑ az₁, ∑ az₃, Q2 az₂ * Q1 az₁ * Q3 az₃ * Q1 az₁ * Q2 az₂
          = ∑ az₂, ∑ az₁, Q2 az₂ * Q1 az₁ * (∑ az₃, Q3 az₃) * Q1 az₁ * Q2 az₂ := by
              refine Finset.sum_congr rfl fun az₂ _ ↦ Finset.sum_congr rfl fun az₁ _ ↦ ?_
              simp only [Matrix.mul_sum, Matrix.sum_mul]
        _ = ∑ az₂, ∑ az₁, Q2 az₂ * Q1 az₁ * Q2 az₂ := by
              refine Finset.sum_congr rfl fun az₂ _ ↦ Finset.sum_congr rfl fun az₁ _ ↦ ?_
              rw [(S.bob .c3).sum_effect, Matrix.mul_one, Matrix.mul_assoc (Q2 az₂), hQ1_idem az₁]
        _ = ∑ az₂, Q2 az₂ * (∑ az₁, Q1 az₁) * Q2 az₂ := by
              refine Finset.sum_congr rfl fun az₂ _ ↦ ?_
              simp only [Matrix.mul_sum, Matrix.sum_mul]
        _ = ∑ az₂, Q2 az₂ := by
              refine Finset.sum_congr rfl fun az₂ _ ↦ ?_
              rw [(S.bob .c1).sum_effect, Matrix.mul_one, hQ2_idem az₂]
        _ = 1 := (S.bob .c2).sum_effect
    simp only [M, ← Finset.smul_sum, Finset.sum_add_distrib, hsum1, hsum2]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  -- Pointwise bound using `extractChallengeGuess_spec` (independent of `Y`!).
  have hpoint (B Y : Fin 3 → F) :
      consecutiveSuccess
          (fun az : winningBobSet H s w enc₁ encVec B Y .c1 ↦ (S.bob .c1).effect az.1)
          (fun az : winningBobSet H s w enc₁ encVec B Y .c2 ↦ (S.bob .c2).effect az.1)
          (fun az : winningBobSet H s w enc₁ encVec B Y .c3 ↦ (S.bob .c3).effect az.1)
          (unnormBobState S B Y) ≤
        ∑ az₁ : BobAnswer F, ∑ az₂ : BobAnswer F, ∑ az₃ : BobAnswer F,
          if B (extractChallengeGuess az₁ az₂ az₃).1 = (extractChallengeGuess az₁ az₂ az₃).2 then
            (M az₁ az₂ az₃ * unnormBobState S B Y).trace.re
          else 0 := by
    have hσ_psd := posSemidef_unnormBobState S B Y (hAlice B)
    have hrewrite :
        consecutiveSuccess
            (fun az : winningBobSet H s w enc₁ encVec B Y .c1 ↦ (S.bob .c1).effect az.1)
            (fun az : winningBobSet H s w enc₁ encVec B Y .c2 ↦ (S.bob .c2).effect az.1)
            (fun az : winningBobSet H s w enc₁ encVec B Y .c3 ↦ (S.bob .c3).effect az.1)
            (unnormBobState S B Y) =
          ∑ az₁ ∈ winningBobSet H s w enc₁ encVec B Y .c1,
            ∑ az₂ ∈ winningBobSet H s w enc₁ encVec B Y .c2,
              ∑ az₃ ∈ winningBobSet H s w enc₁ encVec B Y .c3,
                (M az₁ az₂ az₃ * unnormBobState S B Y).trace.re := by
      rw [consecutiveSuccess_restrict_eq Q1 Q2 Q3]
      have hswap (f : BobAnswer F → BobAnswer F → BobAnswer F → ℝ) :
          ∑ az₁ ∈ winningBobSet H s w enc₁ encVec B Y .c1,
            ∑ az₂ ∈ winningBobSet H s w enc₁ encVec B Y .c2,
              ∑ az₃ ∈ winningBobSet H s w enc₁ encVec B Y .c3, f az₁ az₂ az₃ =
          ∑ az₃ ∈ winningBobSet H s w enc₁ encVec B Y .c3,
            ∑ az₂ ∈ winningBobSet H s w enc₁ encVec B Y .c2,
              ∑ az₁ ∈ winningBobSet H s w enc₁ encVec B Y .c1, f az₁ az₂ az₃ := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext az₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      symm
      calc ∑ az₁ ∈ winningBobSet H s w enc₁ encVec B Y .c1,
            ∑ az₂ ∈ winningBobSet H s w enc₁ encVec B Y .c2,
              ∑ az₃ ∈ winningBobSet H s w enc₁ encVec B Y .c3,
                (M az₁ az₂ az₃ * unnormBobState S B Y).trace.re
          = ∑ az₁ ∈ winningBobSet H s w enc₁ encVec B Y .c1,
              ∑ az₂ ∈ winningBobSet H s w enc₁ encVec B Y .c2,
                ∑ az₃ ∈ winningBobSet H s w enc₁ encVec B Y .c3,
                  (1 / 2 : ℝ) *
                    ((Q3 az₃ * Q2 az₂ * Q1 az₁ * unnormBobState S B Y *
                        Q1 az₁ * Q2 az₂).trace.re +
                     (Q3 az₃ * Q1 az₁ * Q2 az₂ * unnormBobState S B Y *
                        Q2 az₂ * Q1 az₁).trace.re) :=
            Finset.sum_congr rfl fun az₁ _ ↦ Finset.sum_congr rfl fun az₂ _ ↦
              Finset.sum_congr rfl fun az₃ _ ↦ hM_trace az₁ az₂ az₃ (unnormBobState S B Y)
        _ = (1 / 2 : ℝ) *
              ((∑ az₁ ∈ winningBobSet H s w enc₁ encVec B Y .c1,
                  ∑ az₂ ∈ winningBobSet H s w enc₁ encVec B Y .c2,
                    ∑ az₃ ∈ winningBobSet H s w enc₁ encVec B Y .c3,
                      (Q3 az₃ * Q2 az₂ * Q1 az₁ * unnormBobState S B Y *
                        Q1 az₁ * Q2 az₂).trace.re) +
               (∑ az₁ ∈ winningBobSet H s w enc₁ encVec B Y .c1,
                  ∑ az₂ ∈ winningBobSet H s w enc₁ encVec B Y .c2,
                    ∑ az₃ ∈ winningBobSet H s w enc₁ encVec B Y .c3,
                      (Q3 az₃ * Q1 az₁ * Q2 az₂ * unnormBobState S B Y *
                        Q2 az₂ * Q1 az₁).trace.re)) := by
            simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = _ := by
            rw [hswap (fun az₁ az₂ az₃ ↦
                  (Q3 az₃ * Q2 az₂ * Q1 az₁ * unnormBobState S B Y * Q1 az₁ * Q2 az₂).trace.re),
                hswap (fun az₁ az₂ az₃ ↦
                  (Q3 az₃ * Q1 az₁ * Q2 az₂ * unnormBobState S B Y * Q2 az₂ * Q1 az₁).trace.re)]
    rw [hrewrite]
    have hnn (az₁ az₂ az₃ : BobAnswer F) :
        0 ≤ (M az₁ az₂ az₃ * unnormBobState S B Y).trace.re :=
      (Complex.nonneg_iff.mp ((hM_psd az₁ az₂ az₃).trace_mul_nonneg hσ_psd)).1
    refine le_trans ?_
      (Finset.sum_le_univ_sum_of_nonneg (s := winningBobSet H s w enc₁ encVec B Y .c1) fun az₁ ↦
        Finset.sum_nonneg fun az₂ _ ↦ Finset.sum_nonneg fun az₃ _ ↦ by
          split_ifs
          · exact hnn az₁ az₂ az₃
          · exact le_rfl)
    refine Finset.sum_le_sum fun az₁ h1 ↦ ?_
    refine le_trans ?_
      (Finset.sum_le_univ_sum_of_nonneg (s := winningBobSet H s w enc₁ encVec B Y .c2) fun az₂ ↦
        Finset.sum_nonneg fun az₃ _ ↦ by
          split_ifs
          · exact hnn az₁ az₂ az₃
          · exact le_rfl)
    refine Finset.sum_le_sum fun az₂ h2 ↦ ?_
    refine le_trans ?_
      (Finset.sum_le_univ_sum_of_nonneg (s := winningBobSet H s w enc₁ encVec B Y .c3) fun az₃ ↦ by
        split_ifs
        · exact hnn az₁ az₂ az₃
        · exact le_rfl)
    refine Finset.sum_le_sum fun az₃ h3 ↦ ?_
    have hguess := extractChallengeGuess_spec hNo
      (mem_winningBobSet.mp h1) (mem_winningBobSet.mp h2) (mem_winningBobSet.mp h3)
    rw [ite_eq_left hguess]
  -- Sum over `Y` first via no-signaling (`sum_unnormBobState`), then sum over `B`.
  let ρB : Matrix κ κ ℂ := partialTraceLeft (pureState S.state)
  have hρB_tr : ρB.trace.re = 1 := by
    rw [trace_partialTraceLeft, trace_pureState, S.norm_state, one_pow, Complex.ofReal_one,
      Complex.one_re]
  have hsum_BY :
      ∑ B : Fin 3 → F, ∑ Y : Fin 3 → F,
          consecutiveSuccess
            (fun az : winningBobSet H s w enc₁ encVec B Y .c1 ↦ (S.bob .c1).effect az.1)
            (fun az : winningBobSet H s w enc₁ encVec B Y .c2 ↦ (S.bob .c2).effect az.1)
            (fun az : winningBobSet H s w enc₁ encVec B Y .c3 ↦ (S.bob .c3).effect az.1)
            (unnormBobState S B Y) ≤
        (Fintype.card F : ℝ) ^ 2 := by
    calc ∑ B : Fin 3 → F, ∑ Y : Fin 3 → F,
            consecutiveSuccess
              (fun az : winningBobSet H s w enc₁ encVec B Y .c1 ↦ (S.bob .c1).effect az.1)
              (fun az : winningBobSet H s w enc₁ encVec B Y .c2 ↦ (S.bob .c2).effect az.1)
              (fun az : winningBobSet H s w enc₁ encVec B Y .c3 ↦ (S.bob .c3).effect az.1)
              (unnormBobState S B Y)
        ≤ ∑ B : Fin 3 → F, ∑ Y : Fin 3 → F,
            ∑ az₁ : BobAnswer F, ∑ az₂ : BobAnswer F, ∑ az₃ : BobAnswer F,
              if B (extractChallengeGuess az₁ az₂ az₃).1 =
                  (extractChallengeGuess az₁ az₂ az₃).2 then
                (M az₁ az₂ az₃ * unnormBobState S B Y).trace.re
              else 0 :=
            Finset.sum_le_sum fun B _ ↦ Finset.sum_le_sum fun Y _ ↦ hpoint B Y
      _ = ∑ B : Fin 3 → F, ∑ az₁ : BobAnswer F, ∑ az₂ : BobAnswer F, ∑ az₃ : BobAnswer F,
            if B (extractChallengeGuess az₁ az₂ az₃).1 =
                (extractChallengeGuess az₁ az₂ az₃).2 then
              (M az₁ az₂ az₃ * ρB).trace.re
            else 0 := by
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun az₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun az₂ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun az₃ _ ↦ ?_
            by_cases hg : B (extractChallengeGuess az₁ az₂ az₃).1 =
                (extractChallengeGuess az₁ az₂ az₃).2
            · simp only [hg, ↓reduceIte, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
                sum_unnormBobState, ρB]
            · simp only [hg, ↓reduceIte, Finset.sum_const_zero]
      _ = ∑ az₁ : BobAnswer F, ∑ az₂ : BobAnswer F, ∑ az₃ : BobAnswer F,
            (Fintype.card F : ℝ) ^ 2 * (M az₁ az₂ az₃ * ρB).trace.re := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun az₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun az₂ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun az₃ _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hcard := card_fin3_coord_eq
              (extractChallengeGuess az₁ az₂ az₃).1 (extractChallengeGuess az₁ az₂ az₃).2
            convert congrArg (Nat.cast (R := ℝ)) hcard using 2
            rw [Nat.cast_pow]
      _ = (Fintype.card F : ℝ) ^ 2 *
            ((∑ az₁, ∑ az₂, ∑ az₃, M az₁ az₂ az₃) * ρB).trace.re := by
            simp only [← Finset.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      _ = (Fintype.card F : ℝ) ^ 2 := by
            rw [hM_sum, Matrix.one_mul, hρB_tr, mul_one]
  rw [avgConsecutiveSuccess]
  have hQ_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card F : ℝ)⁻¹ ^ 3 * ∑ B : Fin 3 → F, ∑ Y : Fin 3 → F,
          consecutiveSuccess
            (fun az : winningBobSet H s w enc₁ encVec B Y .c1 ↦ (S.bob .c1).effect az.1)
            (fun az : winningBobSet H s w enc₁ encVec B Y .c2 ↦ (S.bob .c2).effect az.1)
            (fun az : winningBobSet H s w enc₁ encVec B Y .c3 ↦ (S.bob .c3).effect az.1)
            (unnormBobState S B Y)
      ≤ (Fintype.card F : ℝ)⁻¹ ^ 3 * (Fintype.card F : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_BY (by positivity)
    _ = (Fintype.card F : ℝ)⁻¹ := by field_simp [ne_of_gt hQ_pos]

end QuantumNoSignaling

/-! ### `Theorem 3`, Tightness, and `Theorem 1`
(`main.tex:602-606`, `800-854`) -/

section MainSoundness

/-- Convexity of `x ↦ (max (x - 2 / 3) 0)⁴` on `ℝ` (`main.tex:850-852`). -/
private theorem convexOn_max_sub_two_thirds_pow_four :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (max (x - 2 / 3) 0) ^ 4) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmax : max (a • x + b • y - 2 / 3) 0 ≤
      a * max (x - 2 / 3) 0 + b * max (y - 2 / 3) 0 := by
    simp only [smul_eq_mul]
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    have hx : x - 2 / 3 ≤ max (x - 2 / 3) 0 := le_max_left _ _
    have hy : y - 2 / 3 ≤ max (y - 2 / 3) 0 := le_max_left _ _
    have hsplit : a * x + b * y - 2 / 3 = a * (x - 2 / 3) + b * (y - 2 / 3) := by
      linear_combination (2 / 3 : ℝ) * hab
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hpow_mono :
      (max (a • x + b • y - 2 / 3) 0) ^ 4 ≤
        (a * max (x - 2 / 3) 0 + b * max (y - 2 / 3) 0) ^ 4 :=
    pow_le_pow_left₀ (le_max_right _ _) hmax 4
  have hconv := (convexOn_pow 4).2
    (show max (x - 2 / 3) 0 ∈ Set.Ici (0 : ℝ) from le_max_right _ _)
    (show max (y - 2 / 3) 0 ∈ Set.Ici (0 : ℝ) from le_max_right _ _) ha hb hab
  exact hpow_mono.trans (by simpa only [smul_eq_mul] using hconv)

/-- Soundness bound for any projective quantum strategy of `sternRelGame` (`main.tex:808-854`). -/
private theorem sternRelGame_projective_winProb_le {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    (hNo : IsSDNoInstance H s w)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (S : QuantumStrategy (Fin 3 → F) Challenge (Fin 3 → F) (BobAnswer F) ι κ)
    (hAlice : ∀ B, (S.alice B).toMeasurement.IsProjective)
    (hBob : ∀ c, (S.bob c).toMeasurement.IsProjective) :
    (sternRelGame H s w enc₁ encVec).quantumWinProb S ≤
      2 / 3 + ((n.factorial * 2 ^ (4 * n) : ℝ) / Fintype.card F) ^ (1 / 4 : ℝ) := by
  classical
  set Q : ℝ := (Fintype.card F : ℝ)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  set M_card : ℝ := (n.factorial : ℝ) * (2 : ℝ) ^ (4 * n)
  have hM_pos : 0 < M_card := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (by positivity)
  -- Per-(B, Y) weights `wBY` and conditional winning probabilities `vBY`.
  let pBY (BY : (Fin 3 → F) × (Fin 3 → F)) : ℝ := (unnormBobState S BY.1 BY.2).trace.re
  let wBY (BY : (Fin 3 → F) × (Fin 3 → F)) : ℝ := Q⁻¹ ^ 3 * pBY BY
  let vBY (BY : (Fin 3 → F) × (Fin 3 → F)) : ℝ :=
    if pBY BY = 0 then 0
    else (pBY BY)⁻¹ * ((1 / 3 : ℝ) * ∑ c : Challenge,
      ∑ az ∈ winningBobSet H s w enc₁ encVec BY.1 BY.2 c, S.prob BY.1 c BY.2 az)
  have hp_nonneg (BY : (Fin 3 → F) × (Fin 3 → F)) : 0 ≤ pBY BY := by
    have hpsd := posSemidef_unnormBobState S BY.1 BY.2 (hAlice BY.1)
    exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  have hw_nonneg (BY : (Fin 3 → F) × (Fin 3 → F)) : 0 ≤ wBY BY :=
    mul_nonneg (by positivity) (hp_nonneg BY)
  have hw_sum : ∑ BY : (Fin 3 → F) × (Fin 3 → F), wBY BY = 1 := by
    rw [Fintype.sum_prod_type]
    have htr : (partialTraceLeft (pureState S.state)).trace.re = 1 := by
      rw [trace_partialTraceLeft, trace_pureState, S.norm_state, one_pow, Complex.ofReal_one,
        Complex.one_re]
    have hsumY (B : Fin 3 → F) : ∑ Y : Fin 3 → F, pBY (B, Y) = 1 := by
      simp only [pBY, ← Complex.re_sum, ← Matrix.trace_sum, sum_unnormBobState, htr]
    simp only [wBY, ← Finset.mul_sum, hsumY, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Fintype.card_pi, Finset.prod_const, Fintype.card_fin, Nat.cast_pow]
    change Q ^ 3 * Q⁻¹ ^ 3 = 1
    field_simp [ne_of_gt hQ_pos]
  -- Express `quantumWinProb S` as `∑ BY, wBY BY * vBY BY`.
  have hwin_eq :
      (sternRelGame H s w enc₁ encVec).quantumWinProb S =
        ∑ BY : (Fin 3 → F) × (Fin 3 → F), wBY BY * vBY BY := by
    rw [TwoProverGame.quantumWinProb_eq_sum]
    have hq_prob (B : Fin 3 → F) (c : Challenge) :
        ((sternRelGame H s w enc₁ encVec).questions (B, c)).toReal = Q⁻¹ ^ 3 * (1 / 3 : ℝ) := by
      rw [sternRelGame_questions, Cslib.Probability.PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_challenge, Nat.cast_mul,
        Nat.cast_pow]
      change (Q ^ 3 * 3)⁻¹ = Q⁻¹ ^ 3 * (1 / 3 : ℝ)
      field_simp [ne_of_gt hQ_pos]
    simp_rw [hq_prob, sternRelGame_accepts, ← QuantumStrategy.prob_eq]
    have hinner (B : Fin 3 → F) (c : Challenge) (Y : Fin 3 → F) :
        (∑ az : BobAnswer F, if sternRelAccepts H s w enc₁ encVec B c Y az then
            S.prob B c Y az else 0) =
          ∑ az ∈ winningBobSet H s w enc₁ encVec B Y c, S.prob B c Y az := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext az
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_winningBobSet]
    simp_rw [hinner]
    have hterm_eq (B Y : Fin 3 → F) :
        wBY (B, Y) * vBY (B, Y) =
          Q⁻¹ ^ 3 * ((1 / 3 : ℝ) * ∑ c : Challenge,
            ∑ az ∈ winningBobSet H s w enc₁ encVec B Y c, S.prob B c Y az) := by
      simp only [wBY, vBY]
      by_cases hp0 : pBY (B, Y) = 0
      · rw [ite_eq_left hp0, mul_zero]
        have hzero (c : Challenge) (az : BobAnswer F) : S.prob B c Y az = 0 := by
          have hsum_p : ∑ az' : BobAnswer F, S.prob B c Y az' = pBY (B, Y) := by
            simp_rw [← trace_bob_mul_unnormBobState_re]
            rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, (S.bob c).sum_effect,
              Matrix.one_mul]
          rw [hp0] at hsum_p
          exact (Finset.sum_eq_zero_iff_of_nonneg fun az' _ ↦ S.prob_nonneg B c Y az').mp hsum_p az
            (Finset.mem_univ az)
        simp only [hzero, Finset.sum_const_zero, mul_zero]
      · rw [ite_eq_right hp0, mul_assoc, mul_inv_cancel_left₀ hp0]
    rw [Fintype.sum_prod_type]
    simp_rw [hterm_eq, ← Finset.mul_sum]
    rw [mul_assoc]
    congr 2
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    exact Finset.sum_comm
  -- Pointwise lower bound from `proposition_hard_max` (`main.tex:841`, `846`).
  have hpoint_hard (BY : (Fin 3 → F) × (Fin 3 → F)) :
      wBY BY * (9 * (max (vBY BY - 2 / 3) 0) ^ 4 / (2 * M_card)) ≤
        Q⁻¹ ^ 3 *
          consecutiveSuccess
            (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1 ↦ (S.bob .c1).effect az.1)
            (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2 ↦ (S.bob .c2).effect az.1)
            (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c3 ↦ (S.bob .c3).effect az.1)
            (unnormBobState S BY.1 BY.2) := by
    by_cases hp0 : pBY BY = 0
    · simp only [wBY, hp0, mul_zero, zero_mul]
      exact mul_nonneg (by positivity)
        (consecutiveSuccess_nonneg
          (isOrthProjFamily_restrict (povm_isOrthProjFamily _ (hBob .c1)) _)
          (isOrthProjFamily_restrict (povm_isOrthProjFamily _ (hBob .c2)) _)
          (isOrthProjFamily_restrict (povm_isOrthProjFamily _ (hBob .c3)) _)
          (posSemidef_unnormBobState S BY.1 BY.2 (hAlice BY.1)))
    · have hp_pos : 0 < pBY BY := lt_of_le_of_ne (hp_nonneg BY) (Ne.symm hp0)
      let σ : Matrix κ κ ℂ := ((pBY BY)⁻¹ : ℝ) • unnormBobState S BY.1 BY.2
      have hσ : IsDensityMatrix σ := by
        refine ⟨(posSemidef_unnormBobState S BY.1 BY.2 (hAlice BY.1)).smul (by positivity), ?_⟩
        have htr_re : (unnormBobState S BY.1 BY.2).trace = (pBY BY : ℂ) := by
          have hnn := Complex.nonneg_iff.mp
            (posSemidef_unnormBobState S BY.1 BY.2 (hAlice BY.1)).trace_nonneg
          exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact hnn.2.symm)
        rw [Matrix.trace_smul, htr_re, Complex.real_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hp0, Complex.ofReal_one]
      have hP1 := isOrthProjFamily_restrict (povm_isOrthProjFamily _ (hBob .c1))
        (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1)
      have hP2 := isOrthProjFamily_restrict (povm_isOrthProjFamily _ (hBob .c2))
        (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2)
      have hP3 := isOrthProjFamily_restrict (povm_isOrthProjFamily _ (hBob .c3))
        (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c3)
      have hhard := proposition_hard_max hP1 hP2 hP3 hσ
      have hv_eq :
          (1 / 3 : ℝ) *
            (((∑ s₁ : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1, (S.bob .c1).effect s₁.1) *
                σ).trace.re +
             ((∑ s₂ : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2, (S.bob .c2).effect s₂.1) *
                σ).trace.re +
             ((∑ s₃ : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c3, (S.bob .c3).effect s₃.1) *
                σ).trace.re) = vBY BY := by
        have htr_c (c : Challenge) :
            ((∑ az : winningBobSet H s w enc₁ encVec BY.1 BY.2 c, (S.bob c).effect az.1) *
                σ).trace.re =
              (pBY BY)⁻¹ * ∑ az ∈ winningBobSet H s w enc₁ encVec BY.1 BY.2 c,
                S.prob BY.1 c BY.2 az := by
          simp only [σ, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
            Complex.re_ofReal_mul, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
            Finset.sum_coe_sort, trace_bob_mul_unnormBobState_re]
        rw [htr_c .c1, htr_c .c2, htr_c .c3]
        simp only [vBY, ite_eq_right hp0, sum_challenge]
        ring
      rw [hv_eq] at hhard
      have hcard_le :
          (Fintype.card (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1) : ℝ) *
              (Fintype.card (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2) : ℝ) ≤ M_card := by
        simp only [Fintype.card_coe]
        have hnat := card_winningBobSet_c1_mul_c2_le H s w enc₁ encVec BY.1 BY.2
        have hcast : ((winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1).card *
            (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2).card : ℝ) ≤
            (n.factorial * 2 ^ (4 * n) : ℝ) := by exact_mod_cast hnat
        simpa only [M_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hstep_card :
          9 * (max (vBY BY - 2 / 3) 0) ^ 4 / (2 * M_card) ≤
            consecutiveSuccess
              (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1 ↦ (S.bob .c1).effect az.1)
              (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2 ↦ (S.bob .c2).effect az.1)
              (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c3 ↦ (S.bob .c3).effect az.1)
              σ := by
        by_cases hcz : (Fintype.card (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1) : ℝ) *
            (Fintype.card (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2) : ℝ) = 0
        · -- If either W₁ or W₂ is empty, then vBY ≤ 2/3, so max (vBY - 2/3) 0 = 0.
          have hv_le : vBY BY ≤ 2 / 3 := by
            have hc_le_one (c : Challenge) :
                (pBY BY)⁻¹ * ∑ az ∈ winningBobSet H s w enc₁ encVec BY.1 BY.2 c,
                  S.prob BY.1 c BY.2 az ≤ 1 := by
              rw [inv_mul_le_one₀ hp_pos]
              have hsum_p : ∑ az' : BobAnswer F, S.prob BY.1 c BY.2 az' = pBY BY := by
                simp_rw [← trace_bob_mul_unnormBobState_re]
                rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, (S.bob c).sum_effect,
                  Matrix.one_mul]
              rw [← hsum_p]
              exact Finset.sum_le_univ_sum_of_nonneg fun az' ↦ S.prob_nonneg BY.1 c BY.2 az'
            have h1 := hc_le_one .c1
            have h2 := hc_le_one .c2
            have h3 := hc_le_one .c3
            simp only [vBY, ite_eq_right hp0, sum_challenge, mul_add]
            rcases mul_eq_zero.mp hcz with hc1 | hc2
            · have hemp : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1 = ∅ :=
                Finset.card_eq_zero.mp (by simpa [Fintype.card_coe] using hc1)
              rw [hemp, Finset.sum_empty, mul_zero]; linarith
            · have hemp : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2 = ∅ :=
                Finset.card_eq_zero.mp (by simpa [Fintype.card_coe] using hc2)
              rw [hemp, Finset.sum_empty, mul_zero]; linarith
          rw [max_eq_right (sub_nonpos.mpr hv_le), zero_pow (by norm_num : 4 ≠ 0), mul_zero,
            zero_div]
          exact consecutiveSuccess_nonneg hP1 hP2 hP3 hσ.posSemidef
        · have hc_pos : 0 < 2 * (Fintype.card (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1) : ℝ) *
              (Fintype.card (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2) : ℝ) := by
            have hnn : 0 ≤ (Fintype.card (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1) : ℝ) *
                (Fintype.card (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2) : ℝ) := by positivity
            have hpos := lt_of_le_of_ne hnn (Ne.symm hcz)
            linarith
          have hdiv :
              9 * (max (vBY BY - 2 / 3) 0) ^ 4 / (2 * M_card) ≤
                9 * (max (vBY BY - 2 / 3) 0) ^ 4 /
                  (2 * (Fintype.card (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1) : ℝ) *
                    (Fintype.card (winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2) : ℝ)) := by
            refine div_le_div_of_nonneg_left (by positivity) hc_pos ?_
            linarith
          exact hdiv.trans hhard
      have hscale_E :
          pBY BY * consecutiveSuccess
              (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1 ↦ (S.bob .c1).effect az.1)
              (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2 ↦ (S.bob .c2).effect az.1)
              (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c3 ↦ (S.bob .c3).effect az.1)
              σ =
            consecutiveSuccess
              (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c1 ↦ (S.bob .c1).effect az.1)
              (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c2 ↦ (S.bob .c2).effect az.1)
              (fun az : winningBobSet H s w enc₁ encVec BY.1 BY.2 .c3 ↦ (S.bob .c3).effect az.1)
              (unnormBobState S BY.1 BY.2) := by
        simp only [consecutiveSuccess_eq, σ, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
          Complex.real_smul, Complex.re_ofReal_mul, ← Finset.mul_sum, ← mul_add]
        rw [← mul_assoc, mul_comm (pBY BY) (1 / 2 : ℝ), mul_assoc, ← mul_assoc (pBY BY),
          mul_inv_cancel₀ hp0, one_mul]
      calc wBY BY * (9 * (max (vBY BY - 2 / 3) 0) ^ 4 / (2 * M_card))
          = Q⁻¹ ^ 3 * (pBY BY * (9 * (max (vBY BY - 2 / 3) 0) ^ 4 / (2 * M_card))) := by
              simp only [wBY, mul_assoc]
        _ ≤ Q⁻¹ ^ 3 * (pBY BY * consecutiveSuccess _ _ _ σ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep_card (le_of_lt hp_pos))
                (by positivity)
        _ = Q⁻¹ ^ 3 * consecutiveSuccess _ _ _ (unnormBobState S BY.1 BY.2) := by rw [hscale_E]
  -- Apply Jensen's inequality and combine with `lemma_eq_C3` (`main.tex:849-854`).
  have hjensen := convexOn_max_sub_two_thirds_pow_four.map_sum_le
    (t := Finset.univ) (w := wBY) (p := vBY)
    (fun BY _ ↦ hw_nonneg BY) hw_sum (fun _ _ ↦ trivial)
  simp only [smul_eq_mul] at hjensen
  rw [← hwin_eq] at hjensen
  have havg_ge :
      9 * (max ((sternRelGame H s w enc₁ encVec).quantumWinProb S - 2 / 3) 0) ^ 4 / (2 * M_card) ≤
        avgConsecutiveSuccess H s w enc₁ encVec S := by
    calc 9 * (max ((sternRelGame H s w enc₁ encVec).quantumWinProb S - 2 / 3) 0) ^ 4 /
            (2 * M_card)
        = (9 / (2 * M_card)) *
            (max ((sternRelGame H s w enc₁ encVec).quantumWinProb S - 2 / 3) 0) ^ 4 := by ring
      _ ≤ (9 / (2 * M_card)) *
            ∑ BY : (Fin 3 → F) × (Fin 3 → F), wBY BY * (max (vBY BY - 2 / 3) 0) ^ 4 :=
            mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ = ∑ BY : (Fin 3 → F) × (Fin 3 → F),
            wBY BY * (9 * (max (vBY BY - 2 / 3) 0) ^ 4 / (2 * M_card)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun BY _ ↦ by ring
      _ ≤ ∑ BY : (Fin 3 → F) × (Fin 3 → F),
            Q⁻¹ ^ 3 * consecutiveSuccess _ _ _ (unnormBobState S BY.1 BY.2) :=
            Finset.sum_le_sum fun BY _ ↦ hpoint_hard BY
      _ = avgConsecutiveSuccess H s w enc₁ encVec S := by
            rw [Fintype.sum_prod_type, avgConsecutiveSuccess, Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ ↦ (Finset.mul_sum _ _ _).symm
  have hC3 := lemma_eq_C3 hNo enc₁ encVec S hAlice hBob
  have hpow4_le :
      (max ((sternRelGame H s w enc₁ encVec).quantumWinProb S - 2 / 3) 0) ^ 4 ≤ M_card / Q := by
    have h1 : 9 * (max ((sternRelGame H s w enc₁ encVec).quantumWinProb S - 2 / 3) 0) ^ 4 /
        (2 * M_card) ≤ Q⁻¹ := havg_ge.trans hC3
    have h2 : 9 * (max ((sternRelGame H s w enc₁ encVec).quantumWinProb S - 2 / 3) 0) ^ 4 ≤
        2 * M_card / Q := by
      rw [div_le_iff₀ (by positivity)] at h1
      calc 9 * (max ((sternRelGame H s w enc₁ encVec).quantumWinProb S - 2 / 3) 0) ^ 4
          ≤ Q⁻¹ * (2 * M_card) := h1
        _ = 2 * M_card / Q := by rw [div_eq_inv_mul]
    have hnn : 0 ≤ M_card / Q := div_nonneg (le_of_lt hM_pos) (le_of_lt hQ_pos)
    rw [mul_div_assoc] at h2
    linarith
  have hroot :
      max ((sternRelGame H s w enc₁ encVec).quantumWinProb S - 2 / 3) 0 ≤
        (M_card / Q) ^ (1 / 4 : ℝ) := by
    have hnn := le_max_right ((sternRelGame H s w enc₁ encVec).quantumWinProb S - 2 / 3) 0
    have hr := Real.rpow_le_rpow (pow_nonneg hnn 4) hpow4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn,
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    exact hr
  have hle : (sternRelGame H s w enc₁ encVec).quantumWinProb S - 2 / 3 ≤
      (M_card / Q) ^ (1 / 4 : ℝ) := (le_max_left _ _).trans hroot
  simpa only [M_card, Q] using (sub_le_iff_le_add'.mp hle)

/-- **Theorem 3 (`main.tex:800-802`)**: on any No instance of `SD(n, k, w)`,
the entangled value `ω*(G^{\mathrm{rel}}_{\mathrm{Stern}})` over all finite-dimensional quantum
strategies satisfies `ω*(G^{\mathrm{rel}}_{\mathrm{Stern}}) ≤ 2 / 3 + (n! · 2^{4n} / Q)^{1/4}`. -/
theorem theorem_GRS {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    (hNo : IsSDNoInstance H s w)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F) :
    (sternRelGame H s w enc₁ encVec).quantumValue ≤
      2 / 3 + ((n.factorial * 2 ^ (4 * n) : ℝ) / Fintype.card F) ^ (1 / 4 : ℝ) := by
  classical
  refine (sternRelGame H s w enc₁ encVec).quantumValue_le
    (add_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)) fun {ι κ} _ _ _ _ S ↦ ?_
  let a₀ : Fin 3 → F := fun _ ↦ 0
  let b₀ : BobAnswer F := ⟨0, 0, 0, 0⟩
  rw [← (sternRelGame H s w enc₁ encVec).quantumWinProb_dilate S a₀ b₀]
  exact sternRelGame_projective_winProb_le hNo enc₁ encVec (S.dilate a₀ b₀)
    (S.isProjective_alice_dilate a₀ b₀) (S.isProjective_bob_dilate a₀ b₀)

/-- **Classical optimality / tightness of `2 / 3`** (`main.tex:793`): whenever `w ≤ n`, there
exists a deterministic classical strategy (hence an entangled strategy) winning
`G^{\mathrm{rel}}_{\mathrm{Stern}}` with probability at least `2 / 3` (winning on `c = 1` and
`c = 3` unconditionally). -/
theorem two_thirds_le_sternRelGame_quantumValue {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) {w : ℕ} (hw : w ≤ n)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F) :
    (2 / 3 : ℝ) ≤ (sternRelGame H s w enc₁ encVec).quantumValue := by
  classical
  obtain ⟨⟨e', he'⟩⟩ := nonempty_weightSphere hw
  let ha : (Fin 3 → F) → (Fin 3 → F) := fun B i ↦
    match i with
    | ⟨0, _⟩ => fqCommit 0 (B 0) (enc₁ ⟨1, 0⟩)
    | ⟨1, _⟩ => fqCommit 0 (B 1) (encVec 0)
    | ⟨2, _⟩ => fqCommit 0 (B 2) (encVec e')
  let hb : Challenge → BobAnswer F := fun c ↦
    match c with
    | .c1 => ⟨0, encVec 0, 0, encVec e'⟩
    | .c2 => ⟨0, enc₁ ⟨1, 0⟩, 0, encVec e'⟩
    | .c3 => ⟨0, enc₁ ⟨1, 0⟩, 0, encVec 0⟩
  have hwin_c1 (B : Fin 3 → F) :
      sternRelAccepts H s w enc₁ encVec B .c1 (ha B) (hb .c1) := by
    rw [sternRelAccepts_c1_iff]
    refine ⟨rfl, rfl, 0, e', rfl, rfl, ?_⟩
    rw [sternCheckC1_iff, zero_add, he']
  have hwin_c3 (B : Fin 3 → F) :
      sternRelAccepts H s w enc₁ encVec B .c3 (ha B) (hb .c3) := by
    rw [sternRelAccepts_c3_iff]
    refine ⟨rfl, rfl, ⟨1, 0⟩, 0, rfl, rfl, ?_⟩
    rw [sternCheckC3_iff, inv_one, permuteVec_one, Cslib.Code.syndrome_eq, Matrix.mulVec_zero]
  have hprob : (2 / 3 : ℝ) ≤ (sternRelGame H s w enc₁ encVec).winProb ha hb := by
    rw [← TwoProverGame.quantumWinProb_ofDeterministic, TwoProverGame.quantumWinProb_eq_sum]
    set Q : ℝ := (Fintype.card F : ℝ)
    have hQ_pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
    have hq_prob (B : Fin 3 → F) (c : Challenge) :
        ((sternRelGame H s w enc₁ encVec).questions (B, c)).toReal = Q⁻¹ ^ 3 * (1 / 3 : ℝ) := by
      rw [sternRelGame_questions, Cslib.Probability.PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_challenge, Nat.cast_mul,
        Nat.cast_pow]
      change (Q ^ 3 * 3)⁻¹ = Q⁻¹ ^ 3 * (1 / 3 : ℝ)
      field_simp [ne_of_gt hQ_pos]
    simp_rw [hq_prob, sternRelGame_accepts, ← QuantumStrategy.prob_eq]
    have hdet_prob (B : Fin 3 → F) (c : Challenge) (Y : Fin 3 → F) (az : BobAnswer F) :
        (QuantumStrategy.ofDeterministic ha hb).prob B c Y az =
          if Y = ha B ∧ az = hb c then 1 else 0 := by
      have h := QuantumStrategy.answers_ofDeterministic ha hb B c
      have happ := congrArg (fun p ↦ (p (Y, az)).toReal) h
      rw [QuantumStrategy.answers_apply, ← QuantumStrategy.prob_eq,
        ENNReal.toReal_ofReal (QuantumStrategy.prob_nonneg _ _ _ _ _), PMF.pure_apply] at happ
      rw [happ]
      by_cases heq : (Y, az) = (ha B, hb c)
      · rw [ite_eq_left heq, ENNReal.toReal_one, ite_eq_left (Prod.mk.inj heq)]
      · rw [ite_eq_right heq, ENNReal.toReal_zero, ite_eq_right (fun hp ↦ heq (Prod.ext hp.1 hp.2))]
    simp_rw [hdet_prob]
    have hsum_ind (B : Fin 3 → F) (c : Challenge) :
        (∑ Y : Fin 3 → F, ∑ az : BobAnswer F,
            if sternRelAccepts H s w enc₁ encVec B c Y az then
              if Y = ha B ∧ az = hb c then (1 : ℝ) else 0
            else 0) =
          if sternRelAccepts H s w enc₁ encVec B c (ha B) (hb c) then 1 else 0 := by
      rw [Finset.sum_eq_single (ha B)]
      · rw [Finset.sum_eq_single (hb c)]
        · simp
        · intro az _ haz; simp [haz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro Y _ hY
        exact Finset.sum_eq_zero fun az _ ↦ by simp [hY]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_ind]
    have hch (B : Fin 3 → F) :
        (2 : ℝ) ≤ ∑ c : Challenge,
          if sternRelAccepts H s w enc₁ encVec B c (ha B) (hb c) then (1 : ℝ) else 0 := by
      rw [sum_challenge, ite_eq_left (hwin_c1 B), ite_eq_left (hwin_c3 B)]
      split_ifs <;> norm_num
    have hbound :
        ∑ B : Fin 3 → F, Q⁻¹ ^ 3 * (1 / 3 : ℝ) * 2 ≤
          ∑ B : Fin 3 → F, ∑ c : Challenge,
            Q⁻¹ ^ 3 * (1 / 3 : ℝ) *
              if sternRelAccepts H s w enc₁ encVec B c (ha B) (hb c) then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun B _ ↦ ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hch B) (by positivity)
    have hlhs : ∑ _B : Fin 3 → F, Q⁻¹ ^ 3 * (1 / 3 : ℝ) * 2 = 2 / 3 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
      change Q ^ 3 * (Q⁻¹ ^ 3 * (1 / 3 : ℝ) * 2) = 2 / 3
      field_simp [ne_of_gt hQ_pos]
    linarith
  exact hprob.trans (((sternRelGame H s w enc₁ encVec).winProb_le_value ha hb).trans
    (sternRelGame H s w enc₁ encVec).value_le_quantumValue)

/-- **Theorem 1** (`Section 3`, `main.tex:602-604`):
the 1-round relativistic zero-knowledge protocol (`Figure 1`) has:
1. **Perfect completeness** on every Yes instance,
2. **Perfect zero-knowledge** on every Yes instance (identical transcript `PMF` to the witness-free
   simulator for any verifier challenge), and
3. **Unconditional quantum soundness** `≤ 2 / 3 + (n! · 2^{4n} / Q)^{1/4}` on every No instance
   when the relativistic space-time constraints hold. -/
theorem theorem_one {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F) :
    (∀ e, IsSDSolution H s w e →
        ∀ (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a : Fin 3 → F),
          (sternRelGame H s w enc₁ encVec).winProb
            (honestAlice enc₁ encVec H e σ t a) (honestBob enc₁ encVec H e σ t a) = 1) ∧
    (∀ e (he : IsSDSolution H s w e) (B : Fin 3 → F) (c : Challenge),
        honestTranscript enc₁ encVec H e B c =
          simTranscript enc₁ encVec H s w he.weight_le B c) ∧
    (IsSDNoInstance H s w →
        (sternRelGame H s w enc₁ encVec).quantumValue ≤
          2 / 3 + ((n.factorial * 2 ^ (4 * n) : ℝ) / Fintype.card F) ^ (1 / 4 : ℝ)) :=
  ⟨fun _ he σ t a ↦ sternRelGame_honest_winProb he enc₁ encVec σ t a,
   fun _ he B c ↦ perfect_zero_knowledge_one_round he enc₁ encVec B c,
   fun hNo ↦ theorem_GRS hNo enc₁ encVec⟩

/-- Concrete soundness corollary from `Section 3` (`main.tex:606`):
taking any finite field of size `Q ≥ 10^{12} · n! · 2^{4n}` yields quantum soundness at most
`2 / 3 + 0.001`. -/
theorem theorem_one_concrete_Q {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    (hNo : IsSDNoInstance H s w)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (hQ : 10 ^ 12 * (n.factorial * 2 ^ (4 * n)) ≤ Fintype.card F) :
    (sternRelGame H s w enc₁ encVec).quantumValue ≤ 2 / 3 + 1 / 1000 := by
  have h := theorem_GRS hNo enc₁ encVec
  have hQ_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hQ_real : (10 : ℝ) ^ (12 : ℕ) * ((n.factorial : ℝ) * 2 ^ (4 * n)) ≤ Fintype.card F := by
    exact_mod_cast hQ
  have hdiv : ((n.factorial * 2 ^ (4 * n) : ℝ) / Fintype.card F) ≤ (1 / 1000 : ℝ) ^ (4 : ℕ) := by
    rw [div_le_iff₀ hQ_pos]
    have hcoeff : (1 / 1000 : ℝ) ^ (4 : ℕ) * (10 : ℝ) ^ (12 : ℕ) = 1 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left hQ_real (by positivity : (0 : ℝ) ≤ (1 / 1000 : ℝ) ^ 4)]
  have hroot :
      ((n.factorial * 2 ^ (4 * n) : ℝ) / Fintype.card F) ^ (1 / 4 : ℝ) ≤ 1 / 1000 := by
    calc ((n.factorial * 2 ^ (4 * n) : ℝ) / Fintype.card F) ^ (1 / 4 : ℝ)
        ≤ ((1 / 1000 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
      _ = 1 / 1000 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
  linarith

end MainSoundness

end Papers.arxiv_2112_01386
