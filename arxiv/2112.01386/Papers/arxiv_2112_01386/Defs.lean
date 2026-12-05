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

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.PCP.TwoProverGame
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Probability.Uniform
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Core Definitions for the Relativistic Zero-Knowledge Protocol for Syndrome Decoding

This module formalizes the foundational definitions, commitment scheme, Stern protocol,
space-time timing constraints, and two-player entangled game `G^{\mathrm{rel}}_{\mathrm{Stern}}`
from André Chailloux and Yann Barsamian,
*Relativistic zero-knowledge protocol for NP over the internet unconditionally secure against
quantum adversaries* (`arXiv:2112.01386`).

## Main definitions

* `Papers.arxiv_2112_01386.IsSDSolution`, `IsSDYesInstance`, `IsSDNoInstance`:
  Syndrome Decoding `SD(n, k, w)` (`Problem 1`, , `main.tex:557-563`).
* `Papers.arxiv_2112_01386.fqCommit`: the relativistic `𝔽_Q` string commitment (`main.tex:545`).
* `Papers.arxiv_2112_01386.Challenge`, `SternFirstVal`, `permuteVec`,
  `sternCheckC1`, `sternCheckC2`, `sternCheckC3`: Stern's single-round protocol
  (`Appendix B`, `main.tex:720-763`).
* `Papers.arxiv_2112_01386.BobAnswer`, `sternRelAccepts`, `sternRelGame`:
  the 1-round relativistic protocol (`Figure 1`, `main.tex:578-598`) and its two-player game
  `G^{\mathrm{rel}}_{\mathrm{Stern}}` (`main.tex:776-791`) built on `Cslib.PCP.TwoProverGame`.
* `Papers.arxiv_2112_01386.phase1Duration`, `phase2Duration`, `roundStart1`, `roundStart2`:
  the timing-shift relations (`Section 4`, `Eq. (1)-(2)`, `main.tex:618-626`).

## Main results

* `Papers.arxiv_2112_01386.fqCommit_hiding`, `fqCommit_binding`:
  perfect hiding and algebraic binding of the `𝔽_Q` commitment (`main.tex:550-551`, `868-874`).
* `Papers.arxiv_2112_01386.stern_completeness_c1`, `stern_completeness_c2`,
  `stern_completeness_c3`: perfect completeness of Stern's protocol (`main.tex:743-749`).
* `Papers.arxiv_2112_01386.stern_three_special_soundness`:
  3-special soundness (`Proposition 1`, , `main.tex:752-759`).
* `Papers.arxiv_2112_01386.honest_sternRelAccepts`:
  perfect completeness of the 1-round relativistic protocol (`Figure 1`, `main.tex:578-598`).
* `Papers.arxiv_2112_01386.timing_constraint_phase1`, `timing_constraint_phase2`:
  exact shifted timing-constraint equivalences (`main.tex:621-624`).
-/

public section

namespace Papers.arxiv_2112_01386

open Matrix Finset

/-! ### Syndrome Decoding Problem (`Problem 1`, ) -/

section SyndromeDecoding

/-- A solution to the Syndrome Decoding problem `SD(n, k, w)` (`main.tex:557-563`):
a binary vector `e : Fin n → ZMod 2` with syndrome `H *ᵥ e = s` and Hamming weight `w`. -/
def IsSDSolution {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (s : Fin (n - k) → ZMod 2) (w : ℕ) (e : Fin n → ZMod 2) : Prop :=
  Cslib.Code.syndrome H e = s ∧ hammingNorm e = w

/-- A Yes instance of `SD(n, k, w)` (`main.tex:565`): a solution exists. -/
def IsSDYesInstance {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (s : Fin (n - k) → ZMod 2) (w : ℕ) : Prop :=
  ∃ e : Fin n → ZMod 2, IsSDSolution H s w e

/-- A No instance of `SD(n, k, w)` (`main.tex:565`): no solution exists. -/
def IsSDNoInstance {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (s : Fin (n - k) → ZMod 2) (w : ℕ) : Prop :=
  ¬ IsSDYesInstance H s w

theorem IsSDSolution.syndrome_eq {n k : ℕ} {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)}
    {s : Fin (n - k) → ZMod 2} {w : ℕ} {e : Fin n → ZMod 2}
    (h : IsSDSolution H s w e) : Cslib.Code.syndrome H e = s :=
  h.1

theorem IsSDSolution.hammingNorm_eq {n k : ℕ} {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)}
    {s : Fin (n - k) → ZMod 2} {w : ℕ} {e : Fin n → ZMod 2}
    (h : IsSDSolution H s w e) : hammingNorm e = w :=
  h.2

theorem IsSDSolution.weight_le {n k : ℕ} {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)}
    {s : Fin (n - k) → ZMod 2} {w : ℕ} {e : Fin n → ZMod 2}
    (h : IsSDSolution H s w e) : w ≤ n := by
  rw [← h.2]
  simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := e)

theorem isSDSolution_iff {n k : ℕ} {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)}
    {s : Fin (n - k) → ZMod 2} {w : ℕ} {e : Fin n → ZMod 2} :
    IsSDSolution H s w e ↔ Cslib.Code.syndrome H e = s ∧ hammingNorm e = w :=
  Iff.rfl

theorem isSDYesInstance_iff {n k : ℕ} {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)}
    {s : Fin (n - k) → ZMod 2} {w : ℕ} :
    IsSDYesInstance H s w ↔ ∃ e, IsSDSolution H s w e :=
  Iff.rfl

theorem isSDNoInstance_iff {n k : ℕ} {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)}
    {s : Fin (n - k) → ZMod 2} {w : ℕ} :
    IsSDNoInstance H s w ↔ ∀ e, ¬ IsSDSolution H s w e :=
  not_exists

end SyndromeDecoding

/-! ### Relativistic `𝔽_Q` String Commitment (`Section 2`, `main.tex:539-552`) -/

section FQCommitment

/-- The `𝔽_Q` string commitment map `y = a + z * b` (`main.tex:545`, `585`). -/
@[expose] def fqCommit {F : Type*} [Field F] (a b z : F) : F :=
  a + z * b

theorem fqCommit_eq_iff {F : Type*} [Field F] {a b z y : F} :
    fqCommit a b z = y ↔ a = y - z * b := by
  simp only [fqCommit]
  constructor
  · intro h; rw [← h]; ring
  · intro h; rw [h]; ring

theorem fqCommit_sub_mul {F : Type*} [Field F] (a b z : F) :
    fqCommit a b z - z * b = a :=
  (fqCommit_eq_iff.mp rfl).symm

theorem fqCommit_sub_mul_left {F : Type*} [Field F] (y b z : F) :
    fqCommit (y - z * b) b z = y :=
  fqCommit_eq_iff.mpr rfl

/-- **Perfect hiding** of the `𝔽_Q` string commitment (`main.tex:550`):
for any fixed challenge `b` and committed value `z`, a uniformly random mask `a ∈ 𝔽_Q`
induces a uniformly random commitment `y = a + z * b`, independent of `z`. -/
theorem fqCommit_hiding {F : Type*} [Field F] [Fintype F] (b z : F) :
    (Cslib.Probability.PMF.uniformOfFintype F).map (fun a ↦ fqCommit a b z) =
      Cslib.Probability.PMF.uniformOfFintype F := by
  simpa only [fqCommit] using Cslib.Probability.PMF.uniformOfFintype_map_add_right (z * b)

/-- **Algebraic binding** of the `𝔽_Q` string commitment (`main.tex:551`, `868-874`):
two valid openings `(a₁, z₁)` and `(a₂, z₂)` of the same commitment `y` with `z₁ ≠ z₂`
uniquely determine the verifier's random challenge `b = (a₂ - a₁) / (z₁ - z₂)`. -/
theorem fqCommit_binding {F : Type*} [Field F] {a₁ a₂ b z₁ z₂ y : F}
    (h₁ : fqCommit a₁ b z₁ = y) (h₂ : fqCommit a₂ b z₂ = y) (hne : z₁ ≠ z₂) :
    b = (a₂ - a₁) / (z₁ - z₂) := by
  have hsub : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  have heq : (z₁ - z₂) * b = a₂ - a₁ := by
    simp only [fqCommit] at h₁ h₂
    linear_combination h₁ - h₂
  rw [eq_div_iff hsub, mul_comm, heq]

end FQCommitment

/-! ### Stern's Single-Round Protocol (`Appendix B`, `main.tex:720-763`) -/

section SternProtocol

/-- The three challenges `c ∈ {1, 2, 3}` of Stern's protocol (`main.tex:586`, `731`). -/
inductive Challenge : Type
  /-- Challenge `c = 1`: reveal `z₂, z₃` and check `|z₂ + z₃|_H = w`. -/
  | c1
  /-- Challenge `c = 2`: reveal `z₁, z₃` and check `H · σ⁻¹(z₃) = s + s'`. -/
  | c2
  /-- Challenge `c = 3`: reveal `z₁, z₂` and check `H · σ⁻¹(z₂) = s'`. -/
  | c3
  deriving DecidableEq, Repr

/-- Equivalence between `Challenge` and `Fin 3`. -/
def challengeEquivFin3 : Challenge ≃ Fin 3 where
  toFun
    | .c1 => 0
    | .c2 => 1
    | .c3 => 2
  invFun
    | ⟨0, _⟩ => .c1
    | ⟨1, _⟩ => .c2
    | ⟨2, _⟩ => .c3
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeChallenge : Fintype Challenge :=
  Fintype.ofEquiv (Fin 3) challengeEquivFin3.symm

instance instNonemptyChallenge : Nonempty Challenge := ⟨.c1⟩

@[simp] theorem card_challenge : Fintype.card Challenge = 3 := by
  rw [Fintype.card_congr challengeEquivFin3, Fintype.card_fin]

theorem sum_challenge {M : Type*} [AddCommMonoid M] (f : Challenge → M) :
    ∑ c : Challenge, f c = f .c1 + f .c2 + f .c3 := by
  rw [← Equiv.sum_comp challengeEquivFin3.symm, Fin.sum_univ_three]
  rfl

/-- Coordinate permutation `σ(v)` of a binary vector `v : Fin n → ZMod 2` (`main.tex:582`). -/
def permuteVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ v (σ.symm i)

theorem permuteVec_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2)
    (i : Fin n) : permuteVec σ v i = v (σ.symm i) := by
  rfl

@[simp] theorem permuteVec_one {n : ℕ} (v : Fin n → ZMod 2) : permuteVec 1 v = v := by
  rfl

theorem permuteVec_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) :
    permuteVec (σ * τ) v = permuteVec σ (permuteVec τ v) := by
  ext i
  change v ((σ * τ).symm i) = v (τ.symm (σ.symm i))
  rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]

@[simp] theorem permuteVec_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) :
    permuteVec σ⁻¹ (permuteVec σ v) = v := by
  rw [← permuteVec_mul, inv_mul_cancel, permuteVec_one]

@[simp] theorem permuteVec_self_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) :
    permuteVec σ (permuteVec σ⁻¹ v) = v := by
  rw [← permuteVec_mul, mul_inv_cancel, permuteVec_one]

@[simp] theorem permuteVec_add {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : Fin n → ZMod 2) :
    permuteVec σ (u + v) = permuteVec σ u + permuteVec σ v := by
  ext i
  simp [permuteVec]

@[simp] theorem permuteVec_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permuteVec σ (0 : Fin n → ZMod 2) = 0 := by
  rfl

@[simp] theorem hammingNorm_permuteVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) :
    hammingNorm (permuteVec σ v) = hammingNorm v :=
  Equiv.hammingNorm_comp σ.symm v

/-- Characteristic-2 cancellation on binary vectors `Fin n → ZMod 2`. -/
theorem zmod2_vec_add_self {ι : Type*} (v : ι → ZMod 2) : v + v = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize v i = x
  fin_cases x <;> decide

private theorem zmod2_vec_add_cancel_left {ι : Type*} (u v : ι → ZMod 2) : u + (u + v) = v := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]

private theorem zmod2_vec_add_cancel_right {ι : Type*} (u v : ι → ZMod 2) : u + v + v = u := by
  rw [add_assoc, zmod2_vec_add_self, add_zero]

/-- The first committed value `z₁ = (σ, s') ∈ S_n × {0, 1}^{n - k}` in Stern's protocol
(`main.tex:582`, `730`). -/
@[ext] structure SternFirstVal (n k : ℕ) : Type where
  /-- The permutation `σ` acting on `Fin n`. -/
  perm : Equiv.Perm (Fin n)
  /-- The masked syndrome `s' ∈ {0, 1}^{n - k}`. -/
  syndrome : Fin (n - k) → ZMod 2
  deriving DecidableEq

/-- Equivalence between `SternFirstVal n k` and `Equiv.Perm (Fin n) × (Fin (n - k) → ZMod 2)`. -/
def sternFirstValEquiv (n k : ℕ) :
    SternFirstVal n k ≃ Equiv.Perm (Fin n) × (Fin (n - k) → ZMod 2) where
  toFun z := (z.perm, z.syndrome)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSternFirstVal (n k : ℕ) : Fintype (SternFirstVal n k) :=
  Fintype.ofEquiv _ (sternFirstValEquiv n k).symm

instance instNonemptySternFirstVal (n k : ℕ) : Nonempty (SternFirstVal n k) :=
  ⟨⟨1, 0⟩⟩

theorem card_sternFirstVal (n k : ℕ) :
    Fintype.card (SternFirstVal n k) = n.factorial * 2 ^ (n - k) := by
  rw [Fintype.card_congr (sternFirstValEquiv n k), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ZMod.card]

theorem card_sternFirstVal_le (n k : ℕ) :
    Fintype.card (SternFirstVal n k) ≤ n.factorial * 2 ^ n := by
  rw [card_sternFirstVal]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n k))

/-- Stern verification predicate for challenge `c = 1`: `|z₂ + z₃|_H = w`
(`main.tex:591`, `736`, `784`). -/
def sternCheckC1 {n : ℕ} (w : ℕ) (z₂ z₃ : Fin n → ZMod 2) : Prop :=
  hammingNorm (z₂ + z₃) = w

/-- Stern verification predicate for challenge `c = 2`: `H · σ⁻¹(z₃) = s + s'`
(`main.tex:592`, `737`, `785`). -/
def sternCheckC2 {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (s : Fin (n - k) → ZMod 2) (z₁ : SternFirstVal n k) (z₃ : Fin n → ZMod 2) : Prop :=
  Cslib.Code.syndrome H (permuteVec z₁.perm⁻¹ z₃) = s + z₁.syndrome

/-- Stern verification predicate for challenge `c = 3`: `H · σ⁻¹(z₂) = s'`
(`main.tex:593`, `738`, `786`). -/
def sternCheckC3 {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (z₁ : SternFirstVal n k) (z₂ : Fin n → ZMod 2) : Prop :=
  Cslib.Code.syndrome H (permuteVec z₁.perm⁻¹ z₂) = z₁.syndrome

theorem sternCheckC1_iff {n : ℕ} (w : ℕ) (z₂ z₃ : Fin n → ZMod 2) :
    sternCheckC1 w z₂ z₃ ↔ hammingNorm (z₂ + z₃) = w :=
  Iff.rfl

theorem sternCheckC2_iff {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (s : Fin (n - k) → ZMod 2) (z₁ : SternFirstVal n k) (z₃ : Fin n → ZMod 2) :
    sternCheckC2 H s z₁ z₃ ↔
      Cslib.Code.syndrome H (permuteVec z₁.perm⁻¹ z₃) = s + z₁.syndrome :=
  Iff.rfl

theorem sternCheckC3_iff {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (z₁ : SternFirstVal n k) (z₂ : Fin n → ZMod 2) :
    sternCheckC3 H z₁ z₂ ↔
      Cslib.Code.syndrome H (permuteVec z₁.perm⁻¹ z₂) = z₁.syndrome :=
  Iff.rfl

instance instDecidableSternCheckC1 {n : ℕ} (w : ℕ) (z₂ z₃ : Fin n → ZMod 2) :
    Decidable (sternCheckC1 w z₂ z₃) :=
  inferInstanceAs (Decidable (hammingNorm (z₂ + z₃) = w))

instance instDecidableSternCheckC2 {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (s : Fin (n - k) → ZMod 2) (z₁ : SternFirstVal n k) (z₃ : Fin n → ZMod 2) :
    Decidable (sternCheckC2 H s z₁ z₃) :=
  inferInstanceAs (Decidable (Cslib.Code.syndrome H (permuteVec z₁.perm⁻¹ z₃) = s + z₁.syndrome))

instance instDecidableSternCheckC3 {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (z₁ : SternFirstVal n k) (z₂ : Fin n → ZMod 2) :
    Decidable (sternCheckC3 H z₁ z₂) :=
  inferInstanceAs (Decidable (Cslib.Code.syndrome H (permuteVec z₁.perm⁻¹ z₂) = z₁.syndrome))

/-- Honest first committed value `z₁ = (σ, H t)` (`main.tex:582`, `730`). -/
def honestZ1 {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) : SternFirstVal n k :=
  ⟨σ, Cslib.Code.syndrome H t⟩

@[simp] theorem honestZ1_perm {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) : (honestZ1 H σ t).perm = σ := by
  rfl

@[simp] theorem honestZ1_syndrome {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) :
    (honestZ1 H σ t).syndrome = Cslib.Code.syndrome H t := by
  rfl

/-- Honest second committed value `z₂ = σ(t)` (`main.tex:582`, `730`). -/
def honestZ2 {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  permuteVec σ t

theorem honestZ2_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) :
    honestZ2 σ t = permuteVec σ t := by
  rfl

/-- Honest third committed value `z₃ = σ(t + e)` (`main.tex:582`, `730`). -/
def honestZ3 {n : ℕ} (σ : Equiv.Perm (Fin n)) (t e : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  permuteVec σ (t + e)

theorem honestZ3_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (t e : Fin n → ZMod 2) :
    honestZ3 σ t e = permuteVec σ (t + e) := by
  rfl

/-- Completeness of Stern's protocol for challenge `c = 1` (`main.tex:746`). -/
theorem stern_completeness_c1 {n k : ℕ} {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)}
    {s : Fin (n - k) → ZMod 2} {w : ℕ} {e : Fin n → ZMod 2}
    (he : IsSDSolution H s w e) (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) :
    sternCheckC1 w (honestZ2 σ t) (honestZ3 σ t e) := by
  simp only [sternCheckC1, honestZ2, honestZ3, ← permuteVec_add,
    zmod2_vec_add_cancel_left, hammingNorm_permuteVec, he.hammingNorm_eq]

/-- Completeness of Stern's protocol for challenge `c = 2` (`main.tex:747`). -/
theorem stern_completeness_c2 {n k : ℕ} {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)}
    {s : Fin (n - k) → ZMod 2} {w : ℕ} {e : Fin n → ZMod 2}
    (he : IsSDSolution H s w e) (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) :
    sternCheckC2 H s (honestZ1 H σ t) (honestZ3 σ t e) := by
  simp only [sternCheckC2, honestZ1, honestZ3, permuteVec_inv_self,
    Cslib.Code.syndrome_eq, Matrix.mulVec_add, add_comm (H *ᵥ t)]
  rw [← Cslib.Code.syndrome_eq, he.syndrome_eq]

/-- Completeness of Stern's protocol for challenge `c = 3` (`main.tex:748`). -/
theorem stern_completeness_c3 {n k : ℕ} (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2))
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) :
    sternCheckC3 H (honestZ1 H σ t) (honestZ2 σ t) := by
  simp only [sternCheckC3, honestZ1, honestZ2, permuteVec_inv_self]

/-- **3-special soundness of Stern's protocol** (`Proposition 1`, ,
`main.tex:752-759`): on a No instance of `SD(n, k, w)`, any triple of valid responses to all
three challenges must open at least one of the three commitments to two distinct values. -/
theorem stern_three_special_soundness {n k : ℕ}
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    (hNo : IsSDNoInstance H s w)
    {z2_1 z3_1 : Fin n → ZMod 2} {z1_2 : SternFirstVal n k} {z3_2 : Fin n → ZMod 2}
    {z1_3 : SternFirstVal n k} {z2_3 : Fin n → ZMod 2}
    (h1 : sternCheckC1 w z2_1 z3_1)
    (h2 : sternCheckC2 H s z1_2 z3_2)
    (h3 : sternCheckC3 H z1_3 z2_3) :
    z1_2 ≠ z1_3 ∨ z2_1 ≠ z2_3 ∨ z3_1 ≠ z3_2 := by
  by_contra h
  push Not at h
  obtain ⟨hz1, hz2, hz3⟩ := h
  rw [← hz1] at h3
  rw [← hz2] at h3
  rw [← hz3] at h2
  refine hNo ⟨permuteVec z1_2.perm⁻¹ (z2_1 + z3_1), ?_, ?_⟩
  · simp only [sternCheckC2, sternCheckC3, Cslib.Code.syndrome_eq, permuteVec_add,
      Matrix.mulVec_add] at h2 h3 ⊢
    rw [h3, h2, add_comm s z1_2.syndrome, zmod2_vec_add_cancel_left]
  · simpa only [sternCheckC1, hammingNorm_permuteVec] using h1

end SternProtocol

/-! ### 1-Round Relativistic Protocol & Two-Player Game `G^{\mathrm{rel}}_{\mathrm{Stern}}` -/

section RelativisticGame

/-- Bob's output `AZ = ((a_{c'₁}, z_{c'₁}), (a_{c'₂}, z_{c'₂}))` in
`G^{\mathrm{rel}}_{\mathrm{Stern}}` (`main.tex:586`, `780`, `811`), ordered by increasing
commitment index `c'₁ < c'₂`. -/
@[ext] structure BobAnswer (F : Type*) : Type _ where
  /-- Mask `a_{c'₁}` for the smaller revealed commitment index. -/
  aFirst : F
  /-- Value `z_{c'₁}` for the smaller revealed commitment index. -/
  zFirst : F
  /-- Mask `a_{c'₂}` for the larger revealed commitment index. -/
  aSecond : F
  /-- Value `z_{c'₂}` for the larger revealed commitment index. -/
  zSecond : F
  deriving DecidableEq

/-- Equivalence between `BobAnswer F` and `(F × F) × (F × F)`. -/
def bobAnswerEquiv (F : Type*) : BobAnswer F ≃ (F × F) × (F × F) where
  toFun az := ((az.aFirst, az.zFirst), (az.aSecond, az.zSecond))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeBobAnswer {F : Type*} [Fintype F] : Fintype (BobAnswer F) :=
  Fintype.ofEquiv _ (bobAnswerEquiv F).symm

instance instNonemptyBobAnswer {F : Type*} [h : Nonempty F] : Nonempty (BobAnswer F) :=
  h.elim fun x ↦ ⟨⟨x, x, x, x⟩⟩

/-- Existence of the injective embeddings of `S₁ = S_n × {0, 1}^{n - k}` and `{0, 1}^n` into `𝔽_Q`
whenever `Q ≥ n! · 2^{n - k}` and `Q ≥ 2^n` (`main.tex:791`). -/
theorem exists_stern_embeddings {n k : ℕ} {F : Type*} [Fintype F]
    (h1 : n.factorial * 2 ^ (n - k) ≤ Fintype.card F)
    (h2 : 2 ^ n ≤ Fintype.card F) :
    Nonempty (SternFirstVal n k ↪ F) ∧ Nonempty ((Fin n → ZMod 2) ↪ F) := by
  constructor
  · exact Function.Embedding.nonempty_of_card_le (by rwa [card_sternFirstVal])
  · refine Function.Embedding.nonempty_of_card_le ?_
    simpa only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]
      using h2

/-- Acceptance predicate of `G^{\mathrm{rel}}_{\mathrm{Stern}}` and the checking procedure of
`Figure 1` (`main.tex:588-594`, `782-787`): both revealed commitments verify and decode via
`enc₁` / `encVec` to values satisfying Stern's check for challenge `c`. -/
def sternRelAccepts {n k : ℕ} {F : Type*} [Field F]
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (B : Fin 3 → F) (c : Challenge) (Y : Fin 3 → F) (az : BobAnswer F) : Prop :=
  match c with
  | .c1 =>
      fqCommit az.aFirst (B 1) az.zFirst = Y 1 ∧
      fqCommit az.aSecond (B 2) az.zSecond = Y 2 ∧
      ∃ z₂ z₃ : Fin n → ZMod 2,
        encVec z₂ = az.zFirst ∧ encVec z₃ = az.zSecond ∧ sternCheckC1 w z₂ z₃
  | .c2 =>
      fqCommit az.aFirst (B 0) az.zFirst = Y 0 ∧
      fqCommit az.aSecond (B 2) az.zSecond = Y 2 ∧
      ∃ (z₁ : SternFirstVal n k) (z₃ : Fin n → ZMod 2),
        enc₁ z₁ = az.zFirst ∧ encVec z₃ = az.zSecond ∧ sternCheckC2 H s z₁ z₃
  | .c3 =>
      fqCommit az.aFirst (B 0) az.zFirst = Y 0 ∧
      fqCommit az.aSecond (B 1) az.zSecond = Y 1 ∧
      ∃ (z₁ : SternFirstVal n k) (z₂ : Fin n → ZMod 2),
        enc₁ z₁ = az.zFirst ∧ encVec z₂ = az.zSecond ∧ sternCheckC3 H z₁ z₂

/-- The two-player nonlocal game `G^{\mathrm{rel}}_{\mathrm{Stern}}` (`main.tex:776-791`)
modeled directly as a `Cslib.PCP.TwoProverGame` with uniformly random questions
`(B, c) ∈ 𝔽_Q^3 × {1, 2, 3}`. -/
noncomputable def sternRelGame {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F) :
    Cslib.PCP.TwoProverGame (Fin 3 → F) Challenge (Fin 3 → F) (BobAnswer F) where
  questions := Cslib.Probability.PMF.uniformOfFintype ((Fin 3 → F) × Challenge)
  accepts := sternRelAccepts H s w enc₁ encVec

@[simp] theorem sternRelGame_questions {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F) :
    (sternRelGame H s w enc₁ encVec).questions =
      Cslib.Probability.PMF.uniformOfFintype ((Fin 3 → F) × Challenge) := by
  rfl

@[simp] theorem sternRelGame_accepts {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F) :
    (sternRelGame H s w enc₁ encVec).accepts = sternRelAccepts H s w enc₁ encVec := by
  rfl

theorem sternRelAccepts_c1_iff {n k : ℕ} {F : Type*} [Field F]
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {enc₁ : SternFirstVal n k ↪ F} {encVec : (Fin n → ZMod 2) ↪ F}
    {B Y : Fin 3 → F} {az : BobAnswer F} :
    sternRelAccepts H s w enc₁ encVec B .c1 Y az ↔
      fqCommit az.aFirst (B 1) az.zFirst = Y 1 ∧
      fqCommit az.aSecond (B 2) az.zSecond = Y 2 ∧
      ∃ z₂ z₃ : Fin n → ZMod 2,
        encVec z₂ = az.zFirst ∧ encVec z₃ = az.zSecond ∧ sternCheckC1 w z₂ z₃ := by
  rfl

theorem sternRelAccepts_c2_iff {n k : ℕ} {F : Type*} [Field F]
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {enc₁ : SternFirstVal n k ↪ F} {encVec : (Fin n → ZMod 2) ↪ F}
    {B Y : Fin 3 → F} {az : BobAnswer F} :
    sternRelAccepts H s w enc₁ encVec B .c2 Y az ↔
      fqCommit az.aFirst (B 0) az.zFirst = Y 0 ∧
      fqCommit az.aSecond (B 2) az.zSecond = Y 2 ∧
      ∃ (z₁ : SternFirstVal n k) (z₃ : Fin n → ZMod 2),
        enc₁ z₁ = az.zFirst ∧ encVec z₃ = az.zSecond ∧ sternCheckC2 H s z₁ z₃ := by
  rfl

theorem sternRelAccepts_c3_iff {n k : ℕ} {F : Type*} [Field F]
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {enc₁ : SternFirstVal n k ↪ F} {encVec : (Fin n → ZMod 2) ↪ F}
    {B Y : Fin 3 → F} {az : BobAnswer F} :
    sternRelAccepts H s w enc₁ encVec B .c3 Y az ↔
      fqCommit az.aFirst (B 0) az.zFirst = Y 0 ∧
      fqCommit az.aSecond (B 1) az.zSecond = Y 1 ∧
      ∃ (z₁ : SternFirstVal n k) (z₂ : Fin n → ZMod 2),
        enc₁ z₁ = az.zFirst ∧ encVec z₂ = az.zSecond ∧ sternCheckC3 H z₁ z₂ := by
  rfl

/-- Honest prover `P₁` (Alice) response in Phase 1 of `Figure 1` (`main.tex:585`). -/
def honestAlice {n k : ℕ} {F : Type*} [Field F]
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a B : Fin 3 → F) : Fin 3 → F
  | ⟨0, _⟩ => fqCommit (a 0) (B 0) (enc₁ (honestZ1 H σ t))
  | ⟨1, _⟩ => fqCommit (a 1) (B 1) (encVec (honestZ2 σ t))
  | ⟨2, _⟩ => fqCommit (a 2) (B 2) (encVec (honestZ3 σ t e))

@[simp] theorem honestAlice_zero {n k : ℕ} {F : Type*} [Field F]
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a B : Fin 3 → F) :
    honestAlice enc₁ encVec H e σ t a B 0 = fqCommit (a 0) (B 0) (enc₁ (honestZ1 H σ t)) := by
  rfl

@[simp] theorem honestAlice_one {n k : ℕ} {F : Type*} [Field F]
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a B : Fin 3 → F) :
    honestAlice enc₁ encVec H e σ t a B 1 = fqCommit (a 1) (B 1) (encVec (honestZ2 σ t)) := by
  rfl

@[simp] theorem honestAlice_two {n k : ℕ} {F : Type*} [Field F]
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a B : Fin 3 → F) :
    honestAlice enc₁ encVec H e σ t a B 2 = fqCommit (a 2) (B 2) (encVec (honestZ3 σ t e)) := by
  rfl

/-- Honest prover `P₂` (Bob) response in Phase 2 of `Figure 1` (`main.tex:586`). -/
def honestBob {n k : ℕ} {F : Type*}
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a : Fin 3 → F) :
    Challenge → BobAnswer F
  | .c1 => ⟨a 1, encVec (honestZ2 σ t), a 2, encVec (honestZ3 σ t e)⟩
  | .c2 => ⟨a 0, enc₁ (honestZ1 H σ t), a 2, encVec (honestZ3 σ t e)⟩
  | .c3 => ⟨a 0, enc₁ (honestZ1 H σ t), a 1, encVec (honestZ2 σ t)⟩

@[simp] theorem honestBob_c1 {n k : ℕ} {F : Type*}
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a : Fin 3 → F) :
    honestBob enc₁ encVec H e σ t a .c1 =
      ⟨a 1, encVec (honestZ2 σ t), a 2, encVec (honestZ3 σ t e)⟩ := by
  rfl

@[simp] theorem honestBob_c2 {n k : ℕ} {F : Type*}
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a : Fin 3 → F) :
    honestBob enc₁ encVec H e σ t a .c2 =
      ⟨a 0, enc₁ (honestZ1 H σ t), a 2, encVec (honestZ3 σ t e)⟩ := by
  rfl

@[simp] theorem honestBob_c3 {n k : ℕ} {F : Type*}
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a : Fin 3 → F) :
    honestBob enc₁ encVec H e σ t a .c3 =
      ⟨a 0, enc₁ (honestZ1 H σ t), a 1, encVec (honestZ2 σ t)⟩ := by
  rfl

/-- **Perfect completeness** of the 1-round relativistic zero-knowledge protocol (`Figure 1`,
`main.tex:578-598`, `603`, `767`): on any Yes instance with witness `e`, the honest provers
are accepted for every pre-processing randomness `(σ, t, a)` and every verifier message `(B, c)`. -/
theorem honest_sternRelAccepts {n k : ℕ} {F : Type*} [Field F]
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {e : Fin n → ZMod 2} (he : IsSDSolution H s w e)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a B : Fin 3 → F) (c : Challenge) :
    sternRelAccepts H s w enc₁ encVec B c
      (honestAlice enc₁ encVec H e σ t a B) (honestBob enc₁ encVec H e σ t a c) := by
  cases c with
  | c1 =>
      exact ⟨rfl, rfl, honestZ2 σ t, honestZ3 σ t e, rfl, rfl, stern_completeness_c1 he σ t⟩
  | c2 =>
      exact ⟨rfl, rfl, honestZ1 H σ t, honestZ3 σ t e, rfl, rfl, stern_completeness_c2 he σ t⟩
  | c3 =>
      exact ⟨rfl, rfl, honestZ1 H σ t, honestZ2 σ t, rfl, rfl, stern_completeness_c3 H σ t⟩

/-- Key-recovery witness from three simultaneously winning Bob answers in
`G^{\mathrm{rel}}_{\mathrm{Stern}}` on a No instance (`main.tex:862-874`):
returns a pair `(idx, bHat)` depending solely on `(az₁, az₂, az₃)` such that
whenever all three answers win for `(B, Y)`, we have `B idx = bHat`. -/
noncomputable def extractChallengeGuess {F : Type*} [Field F] [DecidableEq F]
    (az₁ az₂ az₃ : BobAnswer F) : Fin 3 × F :=
  if az₂.zFirst ≠ az₃.zFirst then
    (0, (az₃.aFirst - az₂.aFirst) / (az₂.zFirst - az₃.zFirst))
  else if az₁.zFirst ≠ az₃.zSecond then
    (1, (az₃.aSecond - az₁.aFirst) / (az₁.zFirst - az₃.zSecond))
  else
    (2, (az₂.aSecond - az₁.aSecond) / (az₁.zSecond - az₂.zSecond))

/-- On a No instance of `SD(n, k, w)`, any triple `(az₁, az₂, az₃)` of winning Bob answers
for the same Alice transcript `(B, Y)` determines the coordinate `B (idx)` via
`extractChallengeGuess`, independently of `B` and `Y` (`main.tex:862-874`). -/
theorem extractChallengeGuess_spec {n k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    (hNo : IsSDNoInstance H s w)
    {enc₁ : SternFirstVal n k ↪ F} {encVec : (Fin n → ZMod 2) ↪ F}
    {B Y : Fin 3 → F} {az₁ az₂ az₃ : BobAnswer F}
    (h1 : sternRelAccepts H s w enc₁ encVec B .c1 Y az₁)
    (h2 : sternRelAccepts H s w enc₁ encVec B .c2 Y az₂)
    (h3 : sternRelAccepts H s w enc₁ encVec B .c3 Y az₃) :
    B (extractChallengeGuess az₁ az₂ az₃).1 = (extractChallengeGuess az₁ az₂ az₃).2 := by
  obtain ⟨hc1a, hc1b, z2_1, z3_1, hz2_1, hz3_1, hchk1⟩ := h1
  obtain ⟨hc2a, hc2b, z1_2, z3_2, hz1_2, hz3_2, hchk2⟩ := h2
  obtain ⟨hc3a, hc3b, z1_3, z2_3, hz1_3, hz2_3, hchk3⟩ := h3
  have hcol := stern_three_special_soundness hNo hchk1 hchk2 hchk3
  rw [extractChallengeGuess]
  split_ifs with h0 h1'
  · exact fqCommit_binding hc2a hc3a h0
  · exact fqCommit_binding hc1a hc3b h1'
  · push Not at h0 h1'
    have hz1eq : z1_2 = z1_3 := enc₁.injective (hz1_2.trans (h0.trans hz1_3.symm))
    have hz2eq : z2_1 = z2_3 := encVec.injective (hz2_1.trans (h1'.trans hz2_3.symm))
    have hz3ne : z3_1 ≠ z3_2 := by
      rcases hcol with h | h | h
      · exact absurd hz1eq h
      · exact absurd hz2eq h
      · exact h
    have h2' : az₁.zSecond ≠ az₂.zSecond := by
      intro heq
      exact hz3ne (encVec.injective (hz3_1.trans (heq.trans hz3_2.symm)))
    exact fqCommit_binding hc1b hc2b h2'

end RelativisticGame

/-! ### Space-Time Timing Constraints with Shift `T_s` (`Section 4`, `Eq. (1)-(2)`) -/

section TimingConstraints

/-- Duration of Phase 1 in round `i`: `T^{\mathrm{Phase1}}_i = θ¹_i - τ¹_i` (`main.tex:620`). -/
def phase1Duration (τ₁ θ₁ : ℝ) : ℝ :=
  θ₁ - τ₁

/-- Duration of Phase 2 in round `i`: `T^{\mathrm{Phase2}}_i = θ²_i - τ²_i` (`main.tex:620`). -/
def phase2Duration (τ₂ θ₂ : ℝ) : ℝ :=
  θ₂ - τ₂

/-- Start time of Phase 1 in round `i` (0-indexed): `τ¹_i = T₁ + i · Δ_T` (`main.tex:635`). -/
def roundStart1 (T₁ ΔT : ℝ) (i : ℕ) : ℝ :=
  T₁ + (i : ℝ) * ΔT

/-- Start time of Phase 2 in round `i` (0-indexed): `τ²_i = T₁ + i · Δ_T + T_s`
(`main.tex:635`). -/
def roundStart2 (T₁ ΔT Ts : ℝ) (i : ℕ) : ℝ :=
  T₁ + (i : ℝ) * ΔT + Ts

/-- Equation (1) (`main.tex:622`): the Phase 1 relativistic timing constraint
`θ¹_i < τ²_i + D / c` is equivalent to `T^{\mathrm{Phase1}}_i - T_s < D / c`. -/
theorem timing_constraint_phase1 (T₁ ΔT Ts D c θ₁ : ℝ) (i : ℕ) :
    θ₁ < roundStart2 T₁ ΔT Ts i + D / c ↔
      phase1Duration (roundStart1 T₁ ΔT i) θ₁ - Ts < D / c := by
  simp only [roundStart1, roundStart2, phase1Duration]
  constructor <;> intro h <;> linarith

/-- Equation (2) (`main.tex:623`): the Phase 2 relativistic timing constraint
`θ²_i < τ¹_i + D / c` is equivalent to `T^{\mathrm{Phase2}}_i + T_s < D / c`. -/
theorem timing_constraint_phase2 (T₁ ΔT Ts D c θ₂ : ℝ) (i : ℕ) :
    θ₂ < roundStart1 T₁ ΔT i + D / c ↔
      phase2Duration (roundStart2 T₁ ΔT Ts i) θ₂ + Ts < D / c := by
  simp only [roundStart1, roundStart2, phase2Duration]
  constructor <;> intro h <;> linarith

end TimingConstraints

end Papers.arxiv_2112_01386
