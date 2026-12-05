module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Kumaraswamy, Srinivas Vivek,
   "Cryptanalysis of the Privacy-Preserving Ride-Hailing Service TRACE", arXiv:2111.05238,
   https://arxiv.org/abs/2111.05238, DOI: https://doi.org/10.1007/978-3-030-92518-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Probability.StatisticalDistance
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2111_05238.Defs
public import Papers.arxiv_2111_05238.ProtocolCorrectness
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Attack 2: RS Recovers Exact Locations of RVs and RCs

Formalization of Section 3.2 of Kumaraswamy and Vivek (`arXiv:2111.05238`,
`main.tex:549–614`), refuting Claim 2 (`claim:rs-rc-location`, `main.tex:138–141`)
and Claim 3 (`claim:rs-rv-location`, `main.tex:143–146`).

## Main definitions

* `Papers.arxiv_2111_05238.unpermuteA`: permutation inversion `A'_i` (Eq. (18),
  `eq:ai-permute-rho`, `main.tex:555–559`).
* `Papers.arxiv_2111_05238.attack2Cx`, `attack2Cy`, `attack2Rhs`,
  `SatisfiesAttack2Eq`: linear modular equation eliminating `r_{ij}, α` (Eq. (19),
  `eq:aij-rs`, `main.tex:561–565`).
* `Papers.arxiv_2111_05238.attack2Det12`, `solveAttack2Pair`, `candidateForPerm`,
  `attack2CandidateSet`, `attack2Intersect`: Algorithm 2 (`algo:rs-rv-location`,
  `main.tex:570–603`) producing the candidate sets `S_i` and intersection `⋂_i S_i`.
* `Papers.arxiv_2111_05238.rcSquareVertices`, `recoverRcPickupFromSquare`: RC's
  Step 4 square `S_{RC}` and center recovery (`main.tex:294, 609`).
* `Papers.arxiv_2111_05238.rvInQuadrantScheme`, `rcPickupInQuadrantScheme`:
  Step 2 RV location masking and Step 4 RC square masking modeled as `Cslib`
  `EncScheme`s restricted to distinct locations inside the same quadrant.

## Main results

* `Papers.arxiv_2111_05238.attack2Eq_holds`: Eq. (19) holds unconditionally for
  the true location `(x_V, y_V)` when `ρ = π⁻¹`.
* `Papers.arxiv_2111_05238.attack2CandidateSet_card_le_24`: `|S_i| ≤ 24`
  (`main.tex:607`).
* `Papers.arxiv_2111_05238.mem_attack2CandidateSet_of_det_ne_zero`,
  `mem_attack2Intersect_of_det_ne_zero`, `attack2Intersect_eq_singleton`:
  correctness of Algorithm 2 under the non-degeneracy condition `det₁₂ ≠ 0`, plus
  `algo2_degenerate_counterexample` showing `(x_V, y_V) ∉ S_i` can occur when
  `det₁₂ = 0` under all standing TRACE hypotheses (`main.tex:566, 593`).
* `Papers.arxiv_2111_05238.attack2CandidateSet_invariant`: `S_i` is invariant
  under all nonzero `r_{ij} ∈ (ZMod p)ˣ` and all permutations `π ∈ S_4`.
* `Papers.arxiv_2111_05238.recoverRcPickupFromSquare_eq`,
  `rs_recovers_rc_pickup`, `rs_recovers_rc_takeoff`: exact recovery of RC's
  pick-up and take-off locations (`main.tex:609–612`).
* `Papers.arxiv_2111_05238.claim3_refutation_dist_eq_one`,
  `claim3_refutation_not_perfectlySecret`, `claim2_refutation_dist_eq_one`,
  `claim2_refutation_not_perfectlySecret`: formal refutations of Claims 3 and 2
  showing statistical distance `1` between distinct locations inside the same
  quadrant.
-/

public section

namespace Papers.arxiv_2111_05238

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF

/-! ### Permutation Inversion and Linear Elimination (`eq:ai-permute-rho`, `eq:aij-rs`) -/

/-- Apply a candidate permutation `ρ ∈ S_4` to the received permuted vector `A_i`
(Eq. (18), `eq:ai-permute-rho`, `main.tex:555–559`). -/
@[expose] def unpermuteA {p : ℕ} (A_rec : Fin 4 → MaskedLocPair p)
    (ρ : Equiv.Perm (Fin 4)) : Fin 4 → MaskedLocPair p :=
  fun j ↦ A_rec (ρ j)

/-- Choosing `ρ = π⁻¹` recovers the unpermuted vector `A_{i,0}, ..., A_{i,3}`. -/
@[simp] theorem unpermuteA_inv {p : ℕ} (α : ZMod p) (EN : Fin 4 → MaskedVertex p)
    (P : Point (ZMod p)) (r : Fin 4 → ZMod p) (π : Equiv.Perm (Fin 4)) :
    unpermuteA (maskLocationPermuted p α EN P r π) π.symm =
      maskLocationRaw p α EN P r := by
  funext j
  simp only [unpermuteA, maskLocationPermuted_at, Equiv.apply_symm_apply]

/-- Coefficient of `x_V` in the linearized form of Eq. (19) (`eq:aij-rs`):
`A'_{ij1} EN_{ij2} - A'_{ij2} EN_{ij4}`. -/
@[expose] def attack2Cx {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A' : Fin 4 → MaskedLocPair p) (j : Fin 4) : ZMod p :=
  (A' j).a1 * (EN j).e2 - (A' j).a2 * (EN j).e4

/-- Coefficient of `y_V` in the linearized form of Eq. (19) (`eq:aij-rs`):
`A'_{ij1} EN_{ij3} - A'_{ij2} EN_{ij1}`. -/
@[expose] def attack2Cy {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A' : Fin 4 → MaskedLocPair p) (j : Fin 4) : ZMod p :=
  (A' j).a1 * (EN j).e3 - (A' j).a2 * (EN j).e1

/-- Right-hand side of the linearized form of Eq. (19) (`eq:aij-rs`):
`A'_{ij2} EN_{ij6} - A'_{ij1} EN_{ij5}`. -/
@[expose] def attack2Rhs {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A' : Fin 4 → MaskedLocPair p) (j : Fin 4) : ZMod p :=
  (A' j).a2 * (EN j).e6 - (A' j).a1 * (EN j).e5

/-- Eq. (19) (`eq:aij-rs`, `main.tex:561–565`) for vertex `j`:
`A'_{ij1}(x EN_{ij2} + y EN_{ij3} + EN_{ij5}) = A'_{ij2}(x EN_{ij4} + y EN_{ij1} + EN_{ij6})`. -/
def SatisfiesAttack2Eq {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A' : Fin 4 → MaskedLocPair p) (j : Fin 4) (P : Point (ZMod p)) : Prop :=
  attack2Cx EN A' j * P.x + attack2Cy EN A' j * P.y = attack2Rhs EN A' j

/-- Equivalence between `SatisfiesAttack2Eq` and the literal cross-multiplied form
of Eq. (19) (`main.tex:562–563`). -/
theorem satisfiesAttack2Eq_iff {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A' : Fin 4 → MaskedLocPair p) (j : Fin 4) (P : Point (ZMod p)) :
    SatisfiesAttack2Eq EN A' j P ↔
      (A' j).a1 * (P.x * (EN j).e2 + P.y * (EN j).e3 + (EN j).e5) =
        (A' j).a2 * (P.x * (EN j).e4 + P.y * (EN j).e1 + (EN j).e6) := by
  simp only [SatisfiesAttack2Eq, attack2Cx, attack2Cy, attack2Rhs]
  constructor <;> intro h <;> linear_combination h

instance {p : ℕ} (EN : Fin 4 → MaskedVertex p) (A' : Fin 4 → MaskedLocPair p)
    (j : Fin 4) (P : Point (ZMod p)) : Decidable (SatisfiesAttack2Eq EN A' j P) :=
  inferInstanceAs (Decidable (attack2Cx EN A' j * P.x + attack2Cy EN A' j * P.y =
    attack2Rhs EN A' j))

/-- Unconditional validity of Eq. (19) (`eq:aij-rs`): when `A' = maskLocationRaw`,
the true location `P = (x_V, y_V)` satisfies all four linear equations `j : Fin 4`
with no geometric assumptions. -/
theorem attack2Eq_holds {p : ℕ} (α : ZMod p) (EN : Fin 4 → MaskedVertex p)
    (P : Point (ZMod p)) (r : Fin 4 → ZMod p) (j : Fin 4) :
    SatisfiesAttack2Eq EN (maskLocationRaw p α EN P r) j P := by
  rw [satisfiesAttack2Eq_iff]
  simp only [maskLocationRaw_a1, maskLocationRaw_a2]
  ring

/-! ### 2×2 Cramer Solver and Algorithm 2 (`algo:rs-rv-location`, `main.tex:570–603`) -/

/-- Determinant of the `2 × 2` linear system formed by `j = 0, 1` in Algorithm 2
(`main.tex:589–590`). -/
@[expose] def attack2Det12 {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A' : Fin 4 → MaskedLocPair p) : ZMod p :=
  attack2Cx EN A' 0 * attack2Cy EN A' 1 - attack2Cy EN A' 0 * attack2Cx EN A' 1

/-- Solve the `2 × 2` linear system for `j = 0, 1` over `ZMod p` by Cramer's rule,
returning `none` when `attack2Det12 = 0` (`main.tex:589–591`). -/
@[expose] def solveAttack2Pair {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A' : Fin 4 → MaskedLocPair p) : Option (Point (ZMod p)) :=
  let det := attack2Det12 EN A'
  if det = 0 then none
  else
    let c0x := attack2Cx EN A' 0
    let c0y := attack2Cy EN A' 0
    let r0 := attack2Rhs EN A' 0
    let c1x := attack2Cx EN A' 1
    let c1y := attack2Cy EN A' 1
    let r1 := attack2Rhs EN A' 1
    some ⟨(r0 * c1y - c0y * r1) * det⁻¹, (c0x * r1 - r0 * c1x) * det⁻¹⟩

/-- Exact specification of `solveAttack2Pair` over a prime field `ZMod p`: when
`attack2Det12 EN A' ≠ 0`, `solveAttack2Pair EN A' = some P` iff `P` satisfies
Eq. (19) for `j = 0` and `j = 1`. -/
theorem solveAttack2Pair_eq_some_iff {p : ℕ} [Fact (Nat.Prime p)]
    (EN : Fin 4 → MaskedVertex p) (A' : Fin 4 → MaskedLocPair p)
    (hdet : attack2Det12 EN A' ≠ 0) (P : Point (ZMod p)) :
    solveAttack2Pair EN A' = some P ↔
      SatisfiesAttack2Eq EN A' 0 P ∧ SatisfiesAttack2Eq EN A' 1 P := by
  simp only [solveAttack2Pair, hdet, ↓reduceIte, Option.some.injEq, SatisfiesAttack2Eq]
  set c0x := attack2Cx EN A' 0
  set c0y := attack2Cy EN A' 0
  set r0 := attack2Rhs EN A' 0
  set c1x := attack2Cx EN A' 1
  set c1y := attack2Cy EN A' 1
  set r1 := attack2Rhs EN A' 1
  set det := attack2Det12 EN A'
  have hdet_eq : det = c0x * c1y - c0y * c1x := rfl
  have hinv : det * det⁻¹ = 1 := mul_inv_cancel₀ hdet
  constructor
  · intro h
    subst h
    constructor
    · calc
        c0x * ((r0 * c1y - c0y * r1) * det⁻¹) + c0y * ((c0x * r1 - r0 * c1x) * det⁻¹)
            = r0 * ((c0x * c1y - c0y * c1x) * det⁻¹) := by ring
        _ = r0 * (det * det⁻¹) := by rw [← hdet_eq]
        _ = r0 := by rw [hinv, mul_one]
    · calc
        c1x * ((r0 * c1y - c0y * r1) * det⁻¹) + c1y * ((c0x * r1 - r0 * c1x) * det⁻¹)
            = r1 * ((c0x * c1y - c0y * c1x) * det⁻¹) := by ring
        _ = r1 * (det * det⁻¹) := by rw [← hdet_eq]
        _ = r1 := by rw [hinv, mul_one]
  · rintro ⟨h0, h1⟩
    ext
    · change (r0 * c1y - c0y * r1) * det⁻¹ = P.x
      have hnum : r0 * c1y - c0y * r1 = P.x * det := by
        rw [hdet_eq]; linear_combination -c1y * h0 + c0y * h1
      rw [hnum, mul_assoc, hinv, mul_one]
    · change (c0x * r1 - r0 * c1x) * det⁻¹ = P.y
      have hnum : c0x * r1 - r0 * c1x = P.y * det := by
        rw [hdet_eq]; linear_combination c1x * h0 - c0x * h1
      rw [hnum, mul_assoc, hinv, mul_one]

/-- Single iteration of Algorithm 2's inner loop (`main.tex:586–594`) for a
candidate permutation `ρ ∈ S_4`: solve `j = 0, 1` and verify consistency on
`j = 2, 3`. -/
@[expose] def candidateForPerm {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A_rec : Fin 4 → MaskedLocPair p) (ρ : Equiv.Perm (Fin 4)) : Option (Point (ZMod p)) :=
  let A' := unpermuteA A_rec ρ
  match solveAttack2Pair EN A' with
  | none => none
  | some P =>
    if SatisfiesAttack2Eq EN A' 2 P ∧ SatisfiesAttack2Eq EN A' 3 P then some P else none

/-- Candidate set `S_i` computed by Algorithm 2 for quadrant `i`
(`main.tex:584–594`). -/
@[expose] def attack2CandidateSet {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A_rec : Fin 4 → MaskedLocPair p) : Finset (Point (ZMod p)) :=
  Finset.univ.biUnion fun ρ : Equiv.Perm (Fin 4) ↦ (candidateForPerm EN A_rec ρ).toFinset

/-- Membership characterization of `S_i = attack2CandidateSet EN A_rec`. -/
theorem mem_attack2CandidateSet_iff {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A_rec : Fin 4 → MaskedLocPair p) (P : Point (ZMod p)) :
    P ∈ attack2CandidateSet EN A_rec ↔
      ∃ ρ : Equiv.Perm (Fin 4), candidateForPerm EN A_rec ρ = some P := by
  simp [attack2CandidateSet]

/-- Intersection `⋂_{i=1}^m S_i` computed by Algorithm 2 (`main.tex:596`). -/
@[expose] def attack2Intersect {m p : ℕ} (hm : 0 < m)
    (EN : Fin m → Fin 4 → MaskedVertex p) (A_rec : Fin m → Fin 4 → MaskedLocPair p) :
    Finset (Point (ZMod p)) :=
  (attack2CandidateSet (EN ⟨0, hm⟩) (A_rec ⟨0, hm⟩)).filter
    fun P ↦ ∀ i : Fin m, P ∈ attack2CandidateSet (EN i) (A_rec i)

/-- Membership characterization of `attack2Intersect`. -/
theorem mem_attack2Intersect_iff {m p : ℕ} (hm : 0 < m)
    (EN : Fin m → Fin 4 → MaskedVertex p) (A_rec : Fin m → Fin 4 → MaskedLocPair p)
    (P : Point (ZMod p)) :
    P ∈ attack2Intersect hm EN A_rec ↔
      ∀ i : Fin m, P ∈ attack2CandidateSet (EN i) (A_rec i) := by
  simp only [attack2Intersect, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ⟨0, hm⟩, h⟩⟩

/-- Size bound (`main.tex:607`): each candidate set `S_i` has at most `24`
elements (`|S_4| = 4! = 24`). -/
theorem attack2CandidateSet_card_le_24 {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A_rec : Fin 4 → MaskedLocPair p) :
    (attack2CandidateSet EN A_rec).card ≤ 24 := by
  calc
    (attack2CandidateSet EN A_rec).card
        ≤ ∑ ρ : Equiv.Perm (Fin 4), ((candidateForPerm EN A_rec ρ).toFinset).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _ρ : Equiv.Perm (Fin 4), 1 := by
          refine Finset.sum_le_sum fun ρ _ ↦ ?_
          cases candidateForPerm EN A_rec ρ <;> simp
    _ = Fintype.card (Equiv.Perm (Fin 4)) := by simp
    _ = 24 := by
          rw [Fintype.card_perm, Fintype.card_fin]
          decide

/-- Correctness of `S_i` (`main.tex:566, 593`): whenever the `2 × 2` determinant
at `ρ = π⁻¹` is nonzero (`attack2Det12 ≠ 0`), the true RV location `P` belongs to
`S_i = attack2CandidateSet EN A_rec`. -/
theorem mem_attack2CandidateSet_of_det_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (α : ZMod p)
    (EN : Fin 4 → MaskedVertex p) (P : Point (ZMod p)) (r : Fin 4 → ZMod p)
    (π : Equiv.Perm (Fin 4))
    (hdet : attack2Det12 EN (maskLocationRaw p α EN P r) ≠ 0) :
    P ∈ attack2CandidateSet EN (maskLocationPermuted p α EN P r π) := by
  rw [mem_attack2CandidateSet_iff]
  refine ⟨π.symm, ?_⟩
  simp only [candidateForPerm, unpermuteA_inv]
  have hsolve : solveAttack2Pair EN (maskLocationRaw p α EN P r) = some P :=
    (solveAttack2Pair_eq_some_iff EN _ hdet P).mpr
      ⟨attack2Eq_holds α EN P r 0, attack2Eq_holds α EN P r 1⟩
  rw [hsolve]
  simp [attack2Eq_holds α EN P r 2, attack2Eq_holds α EN P r 3]

/-- Correctness across all `m` quadrants (`main.tex:568, 593`): if `attack2Det12 ≠ 0`
for every node `i`, then `P ∈ ⋂_i S_i`. -/
theorem mem_attack2Intersect_of_det_ne_zero {m p : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m)
    (α : ZMod p) (EN : Fin m → Fin 4 → MaskedVertex p) (P : Point (ZMod p))
    (r : Fin m → Fin 4 → ZMod p) (π : Fin m → Equiv.Perm (Fin 4))
    (hdet : ∀ i : Fin m, attack2Det12 (EN i) (maskLocationRaw p α (EN i) P (r i)) ≠ 0) :
    P ∈ attack2Intersect hm EN
      (fun i ↦ maskLocationPermuted p α (EN i) P (r i) (π i)) := by
  rw [mem_attack2Intersect_iff]
  intro i
  exact mem_attack2CandidateSet_of_det_ne_zero α (EN i) P (r i) (π i) (hdet i)

/-- Unique recovery by Algorithm 2 (`main.tex:568, 595–599`): if `P ∈ ⋂_i S_i` and
no distinct point `Q ≠ P` lies in every `S_i`, then `⋂_i S_i = {P}`. -/
theorem attack2Intersect_eq_singleton {m p : ℕ} (hm : 0 < m)
    (EN : Fin m → Fin 4 → MaskedVertex p) (A_rec : Fin m → Fin 4 → MaskedLocPair p)
    (P : Point (ZMod p))
    (hmem : ∀ i : Fin m, P ∈ attack2CandidateSet (EN i) (A_rec i))
    (hno_fp : ∀ Q : Point (ZMod p), Q ≠ P → ∃ i : Fin m, Q ∉ attack2CandidateSet (EN i) (A_rec i)) :
    attack2Intersect hm EN A_rec = {P} := by
  ext Q
  rw [mem_attack2Intersect_iff, Finset.mem_singleton]
  constructor
  · intro hQ
    by_contra hne
    obtain ⟨i, hi⟩ := hno_fp Q hne
    exact hi (hQ i)
  · rintro rfl
    exact hmem

/-! ### Exact Scaling and Permutation Invariance of `attack2CandidateSet` -/

private lemma candidateForPerm_scale_eq {p : ℕ} [Fact (Nat.Prime p)]
    (EN : Fin 4 → MaskedVertex p) (A₁ A₂ : Fin 4 → MaskedLocPair p)
    (c : Fin 4 → ZMod p) (hc : ∀ j, c j ≠ 0)
    (hscale : ∀ j, (A₁ j).a1 = c j * (A₂ j).a1 ∧ (A₁ j).a2 = c j * (A₂ j).a2)
    (ρ : Equiv.Perm (Fin 4)) :
    candidateForPerm EN A₁ ρ = candidateForPerm EN A₂ ρ := by
  have hcx : ∀ j, attack2Cx EN (unpermuteA A₁ ρ) j = c (ρ j) * attack2Cx EN (unpermuteA A₂ ρ) j :=
    fun j ↦ by
      simp only [attack2Cx, unpermuteA, (hscale (ρ j)).1, (hscale (ρ j)).2]; ring
  have hcy : ∀ j, attack2Cy EN (unpermuteA A₁ ρ) j = c (ρ j) * attack2Cy EN (unpermuteA A₂ ρ) j :=
    fun j ↦ by
      simp only [attack2Cy, unpermuteA, (hscale (ρ j)).1, (hscale (ρ j)).2]; ring
  have hrhs : ∀ j, attack2Rhs EN (unpermuteA A₁ ρ) j =
      c (ρ j) * attack2Rhs EN (unpermuteA A₂ ρ) j := fun j ↦ by
    simp only [attack2Rhs, unpermuteA, (hscale (ρ j)).1, (hscale (ρ j)).2]; ring
  have hdet : attack2Det12 EN (unpermuteA A₁ ρ) =
      (c (ρ 0) * c (ρ 1)) * attack2Det12 EN (unpermuteA A₂ ρ) := by
    simp only [attack2Det12, hcx, hcy]; ring
  have hsat : ∀ j P, SatisfiesAttack2Eq EN (unpermuteA A₁ ρ) j P ↔
      SatisfiesAttack2Eq EN (unpermuteA A₂ ρ) j P := fun j P ↦ by
    simp only [SatisfiesAttack2Eq, hcx, hcy, hrhs]
    have hmul : c (ρ j) * attack2Cx EN (unpermuteA A₂ ρ) j * P.x +
        c (ρ j) * attack2Cy EN (unpermuteA A₂ ρ) j * P.y =
        c (ρ j) * (attack2Cx EN (unpermuteA A₂ ρ) j * P.x +
          attack2Cy EN (unpermuteA A₂ ρ) j * P.y) := by ring
    rw [hmul]
    exact mul_right_inj' (hc (ρ j))
  have hc01 : c (ρ 0) * c (ρ 1) ≠ 0 := mul_ne_zero (hc (ρ 0)) (hc (ρ 1))
  have hsolve : solveAttack2Pair EN (unpermuteA A₁ ρ) = solveAttack2Pair EN (unpermuteA A₂ ρ) := by
    by_cases hd : attack2Det12 EN (unpermuteA A₂ ρ) = 0
    · have hd1 : attack2Det12 EN (unpermuteA A₁ ρ) = 0 := by rw [hdet, hd, mul_zero]
      simp [solveAttack2Pair, hd, hd1]
    · have hd1 : attack2Det12 EN (unpermuteA A₁ ρ) ≠ 0 := by
        rw [hdet]; exact mul_ne_zero hc01 hd
      obtain ⟨P, hP⟩ : ∃ P, solveAttack2Pair EN (unpermuteA A₂ ρ) = some P := by
        simp [solveAttack2Pair, hd]
      rw [hP]
      have h01 := (solveAttack2Pair_eq_some_iff EN (unpermuteA A₂ ρ) hd P).mp hP
      exact (solveAttack2Pair_eq_some_iff EN (unpermuteA A₁ ρ) hd1 P).mpr
        ⟨(hsat 0 P).mpr h01.1, (hsat 1 P).mpr h01.2⟩
  simp only [candidateForPerm, hsolve]
  cases solveAttack2Pair EN (unpermuteA A₂ ρ) with
  | none => rfl
  | some P => simp [hsat 2 P, hsat 3 P]

/-- **Exact invariance of Algorithm 2's candidate set `S_i`**: for ANY nonzero
`α ∈ ZMod p`, ANY nonzero masks `r : Fin 4 → (ZMod p)ˣ`, and ANY permutation
`π ∈ S_4`, the candidate set `S_i` equals the canonical set computed with `α = 1`,
`r = 1`, and `π = 1`. -/
theorem attack2CandidateSet_invariant {p : ℕ} [Fact (Nat.Prime p)] {α : ZMod p} (hα : α ≠ 0)
    (EN : Fin 4 → MaskedVertex p) (P : Point (ZMod p)) (r : Fin 4 → (ZMod p)ˣ)
    (π : Equiv.Perm (Fin 4)) :
    attack2CandidateSet EN (maskLocationPermuted p α EN P (fun j ↦ (r j : ZMod p)) π) =
      attack2CandidateSet EN (maskLocationRaw p 1 EN P (fun _ ↦ 1)) := by
  ext Q
  simp only [mem_attack2CandidateSet_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨π * ρ, ?_⟩
    have hunp : unpermuteA (maskLocationPermuted p α EN P (fun j ↦ (r j : ZMod p)) π) ρ =
        unpermuteA (maskLocationRaw p α EN P (fun j ↦ (r j : ZMod p))) (π * ρ) := by
      funext j; rfl
    have hcand : candidateForPerm EN
        (maskLocationPermuted p α EN P (fun j ↦ (r j : ZMod p)) π) ρ =
        candidateForPerm EN (maskLocationRaw p α EN P (fun j ↦ (r j : ZMod p))) (π * ρ) := by
      simp only [candidateForPerm, hunp]
    rw [hcand] at hρ
    rw [← hρ]
    symm
    exact candidateForPerm_scale_eq EN _ _ (fun j ↦ (r j : ZMod p) * α)
      (fun j ↦ mul_ne_zero (r j).ne_zero hα)
      (fun j ↦ maskLocationRaw_scale p α EN P (fun k ↦ (r k : ZMod p)) j) (π * ρ)
  · rintro ⟨ρ, hρ⟩
    refine ⟨π.symm * ρ, ?_⟩
    have hunp : unpermuteA (maskLocationPermuted p α EN P (fun j ↦ (r j : ZMod p)) π)
        (π.symm * ρ) =
        unpermuteA (maskLocationRaw p α EN P (fun j ↦ (r j : ZMod p))) ρ := by
      funext j
      simp only [unpermuteA, maskLocationPermuted_at, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
    have hcand : candidateForPerm EN
        (maskLocationPermuted p α EN P (fun j ↦ (r j : ZMod p)) π) (π.symm * ρ) =
        candidateForPerm EN (maskLocationRaw p α EN P (fun j ↦ (r j : ZMod p))) ρ := by
      simp only [candidateForPerm, hunp]
    rw [hcand, ← hρ]
    exact candidateForPerm_scale_eq EN _ _ (fun j ↦ (r j : ZMod p) * α)
      (fun j ↦ mul_ne_zero (r j).ne_zero hα)
      (fun j ↦ maskLocationRaw_scale p α EN P (fun k ↦ (r k : ZMod p)) j) ρ

/-! ### Computable 24-Permutation Checker and Concrete Witnesses -/

private def candidateForTuple {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A_rec : Fin 4 → MaskedLocPair p) (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    Option (Point (ZMod p)) :=
  let A' : Fin 4 → MaskedLocPair p
    | 0 => A_rec t.1
    | 1 => A_rec t.2.1
    | 2 => A_rec t.2.2.1
    | 3 => A_rec t.2.2.2
  match solveAttack2Pair EN A' with
  | none => none
  | some P =>
    if SatisfiesAttack2Eq EN A' 2 P ∧ SatisfiesAttack2Eq EN A' 3 P then some P else none

private lemma candidateForPerm_eq_tuple {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A_rec : Fin 4 → MaskedLocPair p) (ρ : Equiv.Perm (Fin 4)) :
    candidateForPerm EN A_rec ρ = candidateForTuple EN A_rec (ρ 0, ρ 1, ρ 2, ρ 3) := by
  have hA : unpermuteA A_rec ρ =
      (fun j : Fin 4 ↦ match j with
        | 0 => A_rec (ρ 0)
        | 1 => A_rec (ρ 1)
        | 2 => A_rec (ρ 2)
        | 3 => A_rec (ρ 3)) := by
    funext j; fin_cases j <;> rfl
  simp only [candidateForPerm, candidateForTuple, hA]

private def permTuples24 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

private lemma perm_tuple_mem_24 (ρ : Equiv.Perm (Fin 4)) :
    (ρ 0, ρ 1, ρ 2, ρ 3) ∈ permTuples24 := by
  have h01 : ρ 0 ≠ ρ 1 := fun h ↦ absurd (ρ.injective h) (by decide)
  have h02 : ρ 0 ≠ ρ 2 := fun h ↦ absurd (ρ.injective h) (by decide)
  have h03 : ρ 0 ≠ ρ 3 := fun h ↦ absurd (ρ.injective h) (by decide)
  have h12 : ρ 1 ≠ ρ 2 := fun h ↦ absurd (ρ.injective h) (by decide)
  have h13 : ρ 1 ≠ ρ 3 := fun h ↦ absurd (ρ.injective h) (by decide)
  have h23 : ρ 2 ≠ ρ 3 := fun h ↦ absurd (ρ.injective h) (by decide)
  generalize ρ 0 = a, ρ 1 = b, ρ 2 = c, ρ 3 = d at h01 h02 h03 h12 h13 h23 ⊢
  revert a b c d h01 h02 h03 h12 h13 h23
  decide

private lemma natCast_ne_zero_of_lt {p n : ℕ} (hpos : 0 < n) (hlt : n < p) :
    (n : ZMod p) ≠ 0 := by
  have : NeZero p := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hv
  omega

private lemma point_ne_of_nat_x {p x₁ y₁ x₂ y₂ : ℕ}
    (hx₁ : x₁ < p) (hx₂ : x₂ < p) (hne : x₁ ≠ x₂) :
    ((⟨x₁, y₁⟩ : Point ℕ).map (Nat.cast : ℕ → ZMod p)) ≠
      ((⟨x₂, y₂⟩ : Point ℕ).map (Nat.cast : ℕ → ZMod p)) := by
  have : NeZero p := ⟨by omega⟩
  intro h
  have hv := congrArg (fun q : Point (ZMod p) ↦ q.x.val) h
  simp only [Point.map_x, ZMod.val_natCast, Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] at hv
  exact hne hv

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ j : Fin 4, P j
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3

/-- Division-free Boolean check: returns `true` iff tuple `t` does NOT produce a
consistent solution (`det = 0` or one of equations `j = 2, 3` fails after clearing
the nonzero denominator `det`). -/
private def tupleNoSolutionB {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A_rec : Fin 4 → MaskedLocPair p) (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  let A' : Fin 4 → MaskedLocPair p
    | 0 => A_rec t.1
    | 1 => A_rec t.2.1
    | 2 => A_rec t.2.2.1
    | 3 => A_rec t.2.2.2
  let det := attack2Det12 EN A'
  let numX := attack2Rhs EN A' 0 * attack2Cy EN A' 1 - attack2Cy EN A' 0 * attack2Rhs EN A' 1
  let numY := attack2Cx EN A' 0 * attack2Rhs EN A' 1 - attack2Rhs EN A' 0 * attack2Cx EN A' 1
  decide (det.val = 0) ||
    !decide ((attack2Cx EN A' 2 * numX + attack2Cy EN A' 2 * numY).val =
      (attack2Rhs EN A' 2 * det).val) ||
    !decide ((attack2Cx EN A' 3 * numX + attack2Cy EN A' 3 * numY).val =
      (attack2Rhs EN A' 3 * det).val)

/-- Division-free Boolean check: returns `true` iff any consistent solution
produced by tuple `t` equals `(x, y)` mod `p`. -/
private def tupleOnlyPointB {p : ℕ} (EN : Fin 4 → MaskedVertex p)
    (A_rec : Fin 4 → MaskedLocPair p) (x y : ℕ) (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  let A' : Fin 4 → MaskedLocPair p
    | 0 => A_rec t.1
    | 1 => A_rec t.2.1
    | 2 => A_rec t.2.2.1
    | 3 => A_rec t.2.2.2
  let det := attack2Det12 EN A'
  let numX := attack2Rhs EN A' 0 * attack2Cy EN A' 1 - attack2Cy EN A' 0 * attack2Rhs EN A' 1
  let numY := attack2Cx EN A' 0 * attack2Rhs EN A' 1 - attack2Rhs EN A' 0 * attack2Cx EN A' 1
  tupleNoSolutionB EN A_rec t ||
    (decide (numX.val = ((x : ZMod p) * det).val) &&
      decide (numY.val = ((y : ZMod p) * det).val))

private lemma zmod_eq_of_val_eq {p : ℕ} [NeZero p] {a b : ZMod p} (h : a.val = b.val) :
    a = b := by
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]

private lemma candidateForTuple_eq_none_of_bool {p : ℕ} [Fact (Nat.Prime p)]
    (EN : Fin 4 → MaskedVertex p) (A_rec : Fin 4 → MaskedLocPair p)
    (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (hb : tupleNoSolutionB EN A_rec t = true) :
    candidateForTuple EN A_rec t = none := by
  let A' : Fin 4 → MaskedLocPair p
    | 0 => A_rec t.1
    | 1 => A_rec t.2.1
    | 2 => A_rec t.2.2.1
    | 3 => A_rec t.2.2.2
  set det := attack2Det12 EN A'
  set numX := attack2Rhs EN A' 0 * attack2Cy EN A' 1 - attack2Cy EN A' 0 * attack2Rhs EN A' 1
  set numY := attack2Cx EN A' 0 * attack2Rhs EN A' 1 - attack2Rhs EN A' 0 * attack2Cx EN A' 1
  by_cases hdet : det = 0
  · have hnone : solveAttack2Pair EN A' = none := by simp [solveAttack2Pair, hdet, det]
    change (match solveAttack2Pair EN A' with
      | none => none
      | some P => if SatisfiesAttack2Eq EN A' 2 P ∧ SatisfiesAttack2Eq EN A' 3 P
          then some P else none) = none
    rw [hnone]
  · have hdet_val : det.val ≠ 0 := by
      intro hz; exact hdet (zmod_eq_of_val_eq (by simpa [ZMod.val_zero] using hz))
    have hsolve : solveAttack2Pair EN A' = some ⟨numX * det⁻¹, numY * det⁻¹⟩ := by
      simp [solveAttack2Pair, hdet, det, numX, numY]
    have hsat_iff : ∀ j : Fin 4,
        SatisfiesAttack2Eq EN A' j ⟨numX * det⁻¹, numY * det⁻¹⟩ ↔
          attack2Cx EN A' j * numX + attack2Cy EN A' j * numY = attack2Rhs EN A' j * det := by
      intro j
      simp only [SatisfiesAttack2Eq]
      have hmul : (attack2Cx EN A' j * (numX * det⁻¹) + attack2Cy EN A' j * (numY * det⁻¹)) * det =
          attack2Cx EN A' j * numX + attack2Cy EN A' j * numY := by
        calc
          (attack2Cx EN A' j * (numX * det⁻¹) + attack2Cy EN A' j * (numY * det⁻¹)) * det
              = (attack2Cx EN A' j * numX + attack2Cy EN A' j * numY) * (det⁻¹ * det) := by ring
          _ = attack2Cx EN A' j * numX + attack2Cy EN A' j * numY := by
                rw [inv_mul_cancel₀ hdet, mul_one]
      constructor
      · intro h; rw [← hmul, h]
      · intro h
        have h' : (attack2Cx EN A' j * (numX * det⁻¹) + attack2Cy EN A' j * (numY * det⁻¹)) * det =
            attack2Rhs EN A' j * det := by rw [hmul, h]
        exact mul_right_cancel₀ hdet h'
    simp only [tupleNoSolutionB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hb
    rcases hb with (hd0 | h2) | h3
    · exact absurd hd0 hdet_val
    · have hn2 : ¬ SatisfiesAttack2Eq EN A' 2 ⟨numX * det⁻¹, numY * det⁻¹⟩ := by
        rw [hsat_iff]; intro heq; exact h2 (congrArg ZMod.val heq)
      change (match solveAttack2Pair EN A' with
        | none => none
        | some P => if SatisfiesAttack2Eq EN A' 2 P ∧ SatisfiesAttack2Eq EN A' 3 P
            then some P else none) = none
      rw [hsolve]
      simp [hn2]
    · have hn3 : ¬ SatisfiesAttack2Eq EN A' 3 ⟨numX * det⁻¹, numY * det⁻¹⟩ := by
        rw [hsat_iff]; intro heq; exact h3 (congrArg ZMod.val heq)
      change (match solveAttack2Pair EN A' with
        | none => none
        | some P => if SatisfiesAttack2Eq EN A' 2 P ∧ SatisfiesAttack2Eq EN A' 3 P
            then some P else none) = none
      rw [hsolve]
      simp [hn3]

private lemma candidateForTuple_only_point_of_bool {p : ℕ} [Fact (Nat.Prime p)]
    (EN : Fin 4 → MaskedVertex p) (A_rec : Fin 4 → MaskedLocPair p) (x y : ℕ)
    (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (hb : tupleOnlyPointB EN A_rec x y t = true)
    (Q : Point (ZMod p)) (hQ : candidateForTuple EN A_rec t = some Q) :
    Q = ((⟨x, y⟩ : Point ℕ).map Nat.cast) := by
  simp only [tupleOnlyPointB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with hnone | ⟨hxval, hyval⟩
  · rw [candidateForTuple_eq_none_of_bool EN A_rec t hnone] at hQ
    cases hQ
  · let A' : Fin 4 → MaskedLocPair p
      | 0 => A_rec t.1
      | 1 => A_rec t.2.1
      | 2 => A_rec t.2.2.1
      | 3 => A_rec t.2.2.2
    set det := attack2Det12 EN A'
    set numX := attack2Rhs EN A' 0 * attack2Cy EN A' 1 - attack2Cy EN A' 0 * attack2Rhs EN A' 1
    set numY := attack2Cx EN A' 0 * attack2Rhs EN A' 1 - attack2Rhs EN A' 0 * attack2Cx EN A' 1
    by_cases hdet : det = 0
    · have hnone : solveAttack2Pair EN A' = none := by simp [solveAttack2Pair, hdet, det]
      change (match solveAttack2Pair EN A' with
        | none => none
        | some P => if SatisfiesAttack2Eq EN A' 2 P ∧ SatisfiesAttack2Eq EN A' 3 P
            then some P else none) = some Q at hQ
      rw [hnone] at hQ
      cases hQ
    · have hsolve : solveAttack2Pair EN A' = some ⟨numX * det⁻¹, numY * det⁻¹⟩ := by
        simp [solveAttack2Pair, hdet, det, numX, numY]
      change (match solveAttack2Pair EN A' with
        | none => none
        | some P => if SatisfiesAttack2Eq EN A' 2 P ∧ SatisfiesAttack2Eq EN A' 3 P
            then some P else none) = some Q at hQ
      rw [hsolve] at hQ
      dsimp only at hQ
      split_ifs at hQ with hok
      have hQeq : Q = ⟨numX * det⁻¹, numY * det⁻¹⟩ := (Option.some.inj hQ).symm
      rw [hQeq]
      have hx : numX = (x : ZMod p) * det := zmod_eq_of_val_eq hxval
      have hy : numY = (y : ZMod p) * det := zmod_eq_of_val_eq hyval
      ext
      · change numX * det⁻¹ = (x : ZMod p)
        rw [hx, mul_inv_cancel_right₀ hdet]
      · change numY * det⁻¹ = (y : ZMod p)
        rw [hy, mul_inv_cancel_right₀ hdet]

private lemma attack2CandidateSet_eq_empty_of_all {p : ℕ} [Fact (Nat.Prime p)]
    (EN : Fin 4 → MaskedVertex p) (A_rec : Fin 4 → MaskedLocPair p)
    (h : permTuples24.all (tupleNoSolutionB EN A_rec) = true) :
    attack2CandidateSet EN A_rec = ∅ := by
  rw [List.all_eq_true] at h
  ext Q
  simp only [mem_attack2CandidateSet_iff, Finset.notMem_empty, iff_false]
  rintro ⟨ρ, hρ⟩
  rw [candidateForPerm_eq_tuple,
    candidateForTuple_eq_none_of_bool EN A_rec _ (h _ (perm_tuple_mem_24 ρ))] at hρ
  cases hρ

private lemma attack2CandidateSet_eq_singleton_of_all {p : ℕ} [Fact (Nat.Prime p)]
    (EN : Fin 4 → MaskedVertex p) (x y : ℕ)
    (hdet : (attack2Det12 EN
      (maskLocationRaw p 1 EN ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1))).val ≠ 0)
    (hall : permTuples24.all
      (tupleOnlyPointB EN
        (maskLocationRaw p 1 EN ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1)) x y) = true) :
    attack2CandidateSet EN
      (maskLocationRaw p 1 EN ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1)) =
      {((⟨x, y⟩ : Point ℕ).map Nat.cast)} := by
  rw [List.all_eq_true] at hall
  have hdet_ne : attack2Det12 EN
      (maskLocationRaw p 1 EN ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1)) ≠ 0 := by
    intro hz; exact hdet (by rw [hz, ZMod.val_zero])
  have hmem : ((⟨x, y⟩ : Point ℕ).map Nat.cast) ∈
      attack2CandidateSet EN
        (maskLocationRaw p 1 EN ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1)) := by
    have hraw : maskLocationPermuted p 1 EN ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1) 1 =
        maskLocationRaw p 1 EN ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1) := rfl
    rw [← hraw]
    exact mem_attack2CandidateSet_of_det_ne_zero (1 : ZMod p) EN
      ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1) 1 hdet_ne
  ext Q
  rw [Finset.mem_singleton]
  constructor
  · intro hQ
    rw [mem_attack2CandidateSet_iff] at hQ
    obtain ⟨ρ, hρ⟩ := hQ
    rw [candidateForPerm_eq_tuple] at hρ
    exact candidateForTuple_only_point_of_bool EN _ x y _ (hall _ (perm_tuple_mem_24 ρ)) Q hρ
  · rintro rfl
    exact hmem

/-- 2-bit mask table `a_{jh} ∈ {2, 3}` for the degenerate Algorithm 2 counterexample
(`p = 96797`, `α = 31`, `Q = [1, 2] × [1, 2]`, `P = (1, 2)`). -/
@[expose] def degenMaskA : Fin 4 → Fin 6 → ℕ :=
  ![![3, 2, 3, 2, 2, 2], ![3, 2, 2, 2, 2, 3], ![3, 2, 2, 2, 3, 2], ![2, 2, 2, 3, 2, 2]]

private def degenEN : Fin 4 → MaskedVertex 96797 :=
  maskQuadrant 96797 ((31 : ℕ) : ZMod 96797) (3 : ZMod 96797)
    ((axisRect 1 1 2 2 : Quadrant ℕ).map Nat.cast)
    (fun j h ↦ (degenMaskA j h : ZMod 96797))

private lemma degen_det_zero_val :
    (attack2Det12 degenEN
      (maskLocationRaw 96797 ((31 : ℕ) : ZMod 96797) degenEN
        ((⟨1, 2⟩ : Point ℕ).map Nat.cast) (fun _ ↦ ((2 : ℕ) : ZMod 96797)))).val = 0 := by
  decide

private lemma degen_all_none :
    permTuples24.all (tupleNoSolutionB degenEN
      (maskLocationRaw 96797 1 degenEN ((⟨1, 2⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1))) = true := by
  decide

/-- **Counterexample to the unconditional membership remark (`main.tex:566, 593`)**:
on valid TRACE parameters (`p = 96797`, `α = 31`, `s = 3`, `k₁ = 17, k₂ = 5,
k₃ = 2, k₄ = 2`, 2-bit masks `a_{jh} ∈ {2, 3}`, 2-bit `r_{ij} = 2`), a valid
quadrant `Q = [1, 2] × [1, 2]`, and RV location `P = (1, 2) ∈ Q`, ALL standing
TRACE hypotheses (`Nat.Prime p`, `Nat.Prime α`, `SecurityParamsValid`, all four
`Step3Bounds`, and `PointInQuadrant`) hold — YET `attack2Det12 = 0` and Algorithm 2
produces `S_i = ∅` for every permutation `π ∈ S_4`, so `P ∉ S_i`. -/
theorem algo2_degenerate_counterexample :
    let p : ℕ := 96797
    let α : ℕ := 31
    let Q : Quadrant ℕ := axisRect 1 1 2 2
    let P : Point ℕ := ⟨1, 2⟩
    let a : Fin 4 → Fin 6 → ℕ := degenMaskA
    let r : Fin 4 → ℕ := fun _ ↦ 2
    let s : ZMod p := 3
    let EN := maskQuadrant p (α : ZMod p) s (Q.map Nat.cast) (fun j h ↦ (a j h : ZMod p))
    Nat.Prime p ∧ Nat.Prime α ∧ SecurityParamsValid 17 5 2 2 ∧
    (∀ j, Step3Bounds p α Q P a r j) ∧
    PointInQuadrant (Q.map (Nat.cast : ℕ → ℤ)) (P.map (Nat.cast : ℕ → ℤ)) ∧
    attack2Det12 EN
      (maskLocationRaw p (α : ZMod p) EN (P.map Nat.cast) (fun j ↦ (r j : ZMod p))) = 0 ∧
    ∀ π : Equiv.Perm (Fin 4),
      attack2CandidateSet EN
        (maskLocationPermuted p (α : ZMod p) EN (P.map Nat.cast) (fun j ↦ (r j : ZMod p)) π) =
      ∅ := by
  dsimp only
  have hp : Nat.Prime 96797 := by norm_num
  have hα : Nat.Prime 31 := by norm_num
  have : Fact (Nat.Prime 96797) := ⟨hp⟩
  refine ⟨hp, hα, (securityParamsValid_iff ..).mpr ⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_⟩
  · intro j
    refine step3Bounds_of_point_bounds (M := 2) (Amax := 3) (axisRect 1 1 2 2) ⟨1, 2⟩
      degenMaskA (fun _ ↦ 2) j
      (fun k ↦ by fin_cases k <;> simp)
      (fun k ↦ by fin_cases k <;> simp)
      (fun h ↦ by fin_cases j <;> fin_cases h <;> decide)
      (by norm_num) (by norm_num)
  · rw [axisRect_map, pointInQuadrant_axisRect_iff (by norm_num) (by norm_num)]
    simp only [Point.map_x, Point.map_y]
    norm_num
  · change attack2Det12 degenEN
      (maskLocationRaw 96797 ((31 : ℕ) : ZMod 96797) degenEN
        ((⟨1, 2⟩ : Point ℕ).map Nat.cast) (fun _ ↦ ((2 : ℕ) : ZMod 96797))) = 0
    exact zmod_eq_of_val_eq (by simpa [ZMod.val_zero] using degen_det_zero_val)
  · intro π
    have hα_ne : ((31 : ℕ) : ZMod 96797) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
    have h2_ne : ((2 : ℕ) : ZMod 96797) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
    let rU : Fin 4 → (ZMod 96797)ˣ := fun _ ↦ Units.mk0 ((2 : ℕ) : ZMod 96797) h2_ne
    have hinv := attack2CandidateSet_invariant hα_ne degenEN
      ((⟨1, 2⟩ : Point ℕ).map Nat.cast) rU π
    change attack2CandidateSet degenEN
      (maskLocationPermuted 96797 ((31 : ℕ) : ZMod 96797) degenEN
        ((⟨1, 2⟩ : Point ℕ).map Nat.cast) (fun j ↦ (rU j : ZMod 96797)) π) = ∅
    rw [hinv]
    exact attack2CandidateSet_eq_empty_of_all _ _ degen_all_none

/-! ### Concrete Unique RV Recovery and Refutation of Claim 3 (`claim:rs-rv-location`) -/

/-- Concrete TRACE quadrant masking used in the Claim 2 and Claim 3 refutations
(`p = 524287`, `α = 67`, `s = 3`, `Q = [1, 4] × [1, 4]`, 2-bit masks `a_{jh} ∈ {2, 3}`). -/
@[expose] def concreteMaskA : Fin 4 → Fin 6 → ℕ :=
  ![![2, 3, 2, 3, 2, 3], ![3, 2, 3, 2, 3, 2], ![2, 2, 3, 3, 2, 3], ![3, 3, 2, 2, 3, 2]]

/-- Masked quadrant `EN` for the concrete TRACE instance `p = 524287, α = 67, s = 3,
Q = [1, 4] × [1, 4]`. -/
@[expose] def concreteEN : Fin 4 → MaskedVertex 524287 :=
  maskQuadrant 524287 ((67 : ℕ) : ZMod 524287) (3 : ZMod 524287)
    ((axisRect 1 1 4 4 : Quadrant ℕ).map Nat.cast)
    (fun j h ↦ (concreteMaskA j h : ZMod 524287))

private lemma prime_524287 : Nat.Prime 524287 := by norm_num

private lemma concrete_cand_eq_singleton (x y : ℕ)
    (hdet : (attack2Det12 concreteEN
      (maskLocationRaw 524287 1 concreteEN ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1))).val ≠ 0)
    (hall : permTuples24.all
      (tupleOnlyPointB concreteEN
        (maskLocationRaw 524287 1 concreteEN ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1)) x y) =
      true)
    (r : Fin 4 → (ZMod 524287)ˣ) (π : Equiv.Perm (Fin 4)) :
    attack2CandidateSet concreteEN
      (maskLocationPermuted 524287 ((67 : ℕ) : ZMod 524287) concreteEN
        ((⟨x, y⟩ : Point ℕ).map Nat.cast) (fun j ↦ (r j : ZMod 524287)) π) =
      {((⟨x, y⟩ : Point ℕ).map Nat.cast)} := by
  have : Fact (Nat.Prime 524287) := ⟨prime_524287⟩
  have hα : ((67 : ℕ) : ZMod 524287) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
  rw [attack2CandidateSet_invariant hα concreteEN _ r π]
  exact attack2CandidateSet_eq_singleton_of_all concreteEN x y hdet hall

private lemma concrete_check_22 :
    (attack2Det12 concreteEN
      (maskLocationRaw 524287 1 concreteEN ((⟨2, 2⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1))).val ≠ 0 ∧
    permTuples24.all
      (tupleOnlyPointB concreteEN
        (maskLocationRaw 524287 1 concreteEN ((⟨2, 2⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1)) 2 2) =
      true := by
  decide

private lemma concrete_check_32 :
    (attack2Det12 concreteEN
      (maskLocationRaw 524287 1 concreteEN ((⟨3, 2⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1))).val ≠ 0 ∧
    permTuples24.all
      (tupleOnlyPointB concreteEN
        (maskLocationRaw 524287 1 concreteEN ((⟨3, 2⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1)) 3 2) =
      true := by
  decide

private lemma concrete_check_11 :
    (attack2Det12 concreteEN
      (maskLocationRaw 524287 1 concreteEN ((⟨1, 1⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1))).val ≠ 0 ∧
    permTuples24.all
      (tupleOnlyPointB concreteEN
        (maskLocationRaw 524287 1 concreteEN ((⟨1, 1⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1)) 1 1) =
      true := by
  decide

private lemma concrete_check_21 :
    (attack2Det12 concreteEN
      (maskLocationRaw 524287 1 concreteEN ((⟨2, 1⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1))).val ≠ 0 ∧
    permTuples24.all
      (tupleOnlyPointB concreteEN
        (maskLocationRaw 524287 1 concreteEN ((⟨2, 1⟩ : Point ℕ).map Nat.cast) (fun _ ↦ 1)) 2 1) =
      true := by
  decide

/-- Concrete end-to-end verification of Algorithm 2 (`algo:rs-rv-location`):
on valid TRACE parameters (`p = 524287`, `α = 67`, `SecurityParamsValid 19 7 2 2`),
for two distinct RV locations `P₁ = (2, 2)` and `P₂ = (3, 2)` BOTH strictly
inside the SAME quadrant `Q = [1, 4] × [1, 4]` (with all `Step3Bounds` satisfied
for every `2`-bit randomness vector `r ∈ {2, 3}⁴`), Algorithm 2 recovers `{P₁}`
and `{P₂}` uniquely for EVERY nonzero `r ∈ ((ZMod p)ˣ)⁴` and EVERY permutation
`π ∈ S_4`. -/
theorem algo2_concrete_unique_recovery :
    let Q : Quadrant ℕ := axisRect 1 1 4 4
    let P₁ : Point ℕ := ⟨2, 2⟩
    let P₂ : Point ℕ := ⟨3, 2⟩
    Nat.Prime 524287 ∧ Nat.Prime 67 ∧ SecurityParamsValid 19 7 2 2 ∧
    PointInQuadrant (Q.map (Nat.cast : ℕ → ℤ)) (P₁.map (Nat.cast : ℕ → ℤ)) ∧
    PointInQuadrant (Q.map (Nat.cast : ℕ → ℤ)) (P₂.map (Nat.cast : ℕ → ℤ)) ∧
    (∀ r : Fin 4 → ℕ, (∀ j, r j ≤ 3) → ∀ j,
      Step3Bounds 524287 67 Q P₁ concreteMaskA r j ∧
      Step3Bounds 524287 67 Q P₂ concreteMaskA r j) ∧
    (∀ (r : Fin 4 → (ZMod 524287)ˣ) (π : Equiv.Perm (Fin 4)),
      attack2CandidateSet concreteEN
        (maskLocationPermuted 524287 ((67 : ℕ) : ZMod 524287) concreteEN
          (P₁.map Nat.cast) (fun j ↦ (r j : ZMod 524287)) π) = {P₁.map Nat.cast} ∧
      attack2CandidateSet concreteEN
        (maskLocationPermuted 524287 ((67 : ℕ) : ZMod 524287) concreteEN
          (P₂.map Nat.cast) (fun j ↦ (r j : ZMod 524287)) π) = {P₂.map Nat.cast}) := by
  dsimp only
  refine ⟨prime_524287, by norm_num,
    (securityParamsValid_iff ..).mpr ⟨by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_⟩
  · rw [axisRect_map, pointInQuadrant_axisRect_iff (by norm_num) (by norm_num)]
    simp only [Point.map_x, Point.map_y]
    norm_num
  · rw [axisRect_map, pointInQuadrant_axisRect_iff (by norm_num) (by norm_num)]
    simp only [Point.map_x, Point.map_y]
    norm_num
  · intro r hr j
    have hrj : r j ≤ 3 := hr j
    have hQx : ∀ k : Fin 4, ((axisRect 1 1 4 4 : Quadrant ℕ).vertex k).x ≤ 4 :=
      fun k ↦ by fin_cases k <;> simp
    have hQy : ∀ k : Fin 4, ((axisRect 1 1 4 4 : Quadrant ℕ).vertex k).y ≤ 4 :=
      fun k ↦ by fin_cases k <;> simp
    have ha : ∀ h : Fin 6, concreteMaskA j h ≤ 3 :=
      fun h ↦ by fin_cases j <;> fin_cases h <;> decide
    exact ⟨step3Bounds_of_point_bounds (M := 4) (Amax := 3) (axisRect 1 1 4 4) ⟨2, 2⟩
        concreteMaskA r j hQx hQy ha (by dsimp only; omega) (by dsimp only; omega),
      step3Bounds_of_point_bounds (M := 4) (Amax := 3) (axisRect 1 1 4 4) ⟨3, 2⟩
        concreteMaskA r j hQx hQy ha (by dsimp only; omega) (by dsimp only; omega)⟩
  · intro r π
    exact ⟨concrete_cand_eq_singleton 2 2 concrete_check_22.1 concrete_check_22.2 r π,
      concrete_cand_eq_singleton 3 2 concrete_check_32.1 concrete_check_32.2 r π⟩

/-- RV's Step 2 location masking restricted to the two distinct points `(2, 2)`
and `(3, 2)` inside the SAME quadrant `Q = [1, 4] × [1, 4]`, packaged as a
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` (with uniform `(r, π)`). -/
noncomputable def rvInQuadrantScheme :
    EncScheme Bool ((Fin 4 → (ZMod 524287)ˣ) × Equiv.Perm (Fin 4))
      (Fin 4 → MaskedLocPair 524287) :=
  have : Fact (Nat.Prime 524287) := ⟨prime_524287⟩
  let pt : Bool → Point (ZMod 524287)
    | false => (⟨2, 2⟩ : Point ℕ).map Nat.cast
    | true => (⟨3, 2⟩ : Point ℕ).map Nat.cast
  EncScheme.ofPure
    (uniformOfFintype ((Fin 4 → (ZMod 524287)ˣ) × Equiv.Perm (Fin 4)))
    (fun k b ↦ maskLocationPermuted 524287 ((67 : ℕ) : ZMod 524287) concreteEN
      (pt b) (fun j ↦ (k.1 j : ZMod 524287)) k.2)
    (fun _ c ↦ if (⟨3, 2⟩ : Point ℕ).map Nat.cast ∈ attack2CandidateSet concreteEN c
      then true else false)
    (fun k b ↦ by
      have hrec := algo2_concrete_unique_recovery.2.2.2.2.2.2 k.1 k.2
      cases b
      · simp only [pt, hrec.1, Finset.mem_singleton]
        have hne : ((⟨3, 2⟩ : Point ℕ).map (Nat.cast : ℕ → ZMod 524287)) ≠
            ((⟨2, 2⟩ : Point ℕ).map Nat.cast) :=
          point_ne_of_nat_x (by omega) (by omega) (by omega)
        simp [hne]
      · simp only [pt, hrec.2, Finset.mem_singleton, ↓reduceIte])

/-- **Disjoint transcript supports for Claim 3 (`claim:rs-rv-location`)**: two
distinct RV locations `(2, 2)` and `(3, 2)` lying inside the SAME quadrant
`[1, 4] × [1, 4]` produce completely disjoint Step 2 message supports across all
nonzero `r` and all permutations `π ∈ S_4`. -/
theorem claim3_refutation_disjoint_support :
    Disjoint (rvInQuadrantScheme.ciphertextDist false).support
      (rvInQuadrantScheme.ciphertextDist true).support := by
  rw [Set.disjoint_left]
  intro c hc0 hc1
  change c ∈ (PMF.bind _ _).support at hc0 hc1
  rw [PMF.mem_support_bind_iff] at hc0 hc1
  obtain ⟨k0, _, hk0⟩ := hc0
  obtain ⟨k1, _, hk1⟩ := hc1
  change c ∈ (PMF.pure _).support at hk0 hk1
  rw [PMF.mem_support_pure_iff] at hk0 hk1
  dsimp only at hk0 hk1
  have hrec0 := (algo2_concrete_unique_recovery.2.2.2.2.2.2 k0.1 k0.2).1
  have hrec1 := (algo2_concrete_unique_recovery.2.2.2.2.2.2 k1.1 k1.2).2
  rw [← hk0] at hrec0
  rw [← hk1] at hrec1
  have hset : ({((⟨2, 2⟩ : Point ℕ).map Nat.cast)} : Finset (Point (ZMod 524287))) =
      {((⟨3, 2⟩ : Point ℕ).map Nat.cast)} := hrec0.symm.trans hrec1
  have hmem : ((⟨2, 2⟩ : Point ℕ).map (Nat.cast : ℕ → ZMod 524287)) =
      ((⟨3, 2⟩ : Point ℕ).map Nat.cast) := Finset.singleton_injective hset
  exact point_ne_of_nat_x (by omega) (by omega) (by omega) hmem

/-- Maximal statistical distance `1` between two distinct RV locations inside the
same quadrant (refuting Claim 3, `claim:rs-rv-location`, `main.tex:143–146`). -/
theorem claim3_refutation_dist_eq_one :
    dist (rvInQuadrantScheme.ciphertextDist false) (rvInQuadrantScheme.ciphertextDist true) = 1 :=
  dist_eq_one_of_disjoint_support claim3_refutation_disjoint_support

/-- **Formal refutation of Claim 3 (`claim:rs-rv-location`, `main.tex:143–146`)**:
RS learns strictly more than the quadrant containing RV — `rvInQuadrantScheme`
is neither perfectly secret nor ciphertext-indistinguishable. -/
theorem claim3_refutation_not_perfectlySecret :
    ¬ rvInQuadrantScheme.PerfectlySecret ∧ ¬ rvInQuadrantScheme.CiphertextIndist := by
  have hnci : ¬ rvInQuadrantScheme.CiphertextIndist := by
    intro hci
    have hdist := claim3_refutation_dist_eq_one
    rw [hci false true, dist_self] at hdist
    exact zero_ne_one hdist
  exact ⟨fun hps ↦ hnci ((EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hps), hnci⟩

/-! ### RC Pick-Up & Take-Off Recovery and Refutation of Claim 2 (`main.tex:609–612`) -/

/-- The four vertices of RC's Step 4 square `S_{RC}` of side `2 R` centered at
`center = (x_{CP}, y_{CP})` (`main.tex:294`):
`(x - R, y - R), (x + R, y - R), (x + R, y + R), (x - R, y + R)`. -/
@[expose] def rcSquareVertices {R : Type*} [Ring R] (center : Point R) (radius : R) :
    Fin 4 → Point R
  | 0 => ⟨center.x - radius, center.y - radius⟩
  | 1 => ⟨center.x + radius, center.y - radius⟩
  | 2 => ⟨center.x + radius, center.y + radius⟩
  | 3 => ⟨center.x - radius, center.y + radius⟩

/-- Recover RC's pick-up location `(x_{CP}, y_{CP})` as the center of `S_{RC}`
from its four vertices (`main.tex:609`). -/
@[expose] def recoverRcPickupFromSquare {p : ℕ} (v : Fin 4 → Point (ZMod p)) :
    Point (ZMod p) where
  x := ((v 0).x + (v 2).x) * (2 : ZMod p)⁻¹
  y := ((v 0).y + (v 2).y) * (2 : ZMod p)⁻¹

/-- Exact center recovery from opposite vertices of `S_{RC}` over any odd prime
field `ZMod p` (`p ≠ 2`, `main.tex:609`). -/
theorem recoverRcPickupFromSquare_eq {p : ℕ} [Fact (Nat.Prime p)] (hp2 : (2 : ZMod p) ≠ 0)
    (center : Point (ZMod p)) (radius : ZMod p) :
    recoverRcPickupFromSquare (rcSquareVertices center radius) = center := by
  ext
  · simp only [recoverRcPickupFromSquare, rcSquareVertices]
    have hsum : (center.x - radius) + (center.x + radius) = center.x * 2 := by ring
    rw [hsum, mul_inv_cancel_right₀ hp2]
  · simp only [recoverRcPickupFromSquare, rcSquareVertices]
    have hsum : (center.y - radius) + (center.y + radius) = center.y * 2 := by ring
    rw [hsum, mul_inv_cancel_right₀ hp2]

/-- The recovered pick-up center also equals the average of all four vertices of
`S_{RC}` over any odd prime field `ZMod p`. -/
theorem recoverRcPickupCentroid_eq {p : ℕ} [Fact (Nat.Prime p)] (hp2 : (2 : ZMod p) ≠ 0)
    (center : Point (ZMod p)) (radius : ZMod p) :
    let v := rcSquareVertices center radius
    Point.mk (((v 0).x + (v 1).x + (v 2).x + (v 3).x) * (4 : ZMod p)⁻¹)
      (((v 0).y + (v 1).y + (v 2).y + (v 3).y) * (4 : ZMod p)⁻¹) = center := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero hp2 hp2
  ext
  · simp only [rcSquareVertices]
    have hsum : (center.x - radius) + (center.x + radius) +
        (center.x + radius) + (center.x - radius) = center.x * 4 := by ring
    rw [hsum, mul_inv_cancel_right₀ h4]
  · simp only [rcSquareVertices]
    have hsum : (center.y - radius) + (center.y - radius) +
        (center.y + radius) + (center.y + radius) = center.y * 4 := by ring
    rw [hsum, mul_inv_cancel_right₀ h4]

/-- **RS recovers RC's exact pick-up location (`main.tex:609`)**: whenever
Algorithm 2 uniquely recovers each of the four masked square vertices
`C₁, C₂, C₃, C₄`, taking the center yields `(x_{CP}, y_{CP})` uniquely. -/
theorem rs_recovers_rc_pickup {m p : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m)
    (hp2 : (2 : ZMod p) ≠ 0) (EN : Fin m → Fin 4 → MaskedVertex p)
    (C : Fin 4 → Fin m → Fin 4 → MaskedLocPair p)
    (center : Point (ZMod p)) (radius : ZMod p)
    (hrec : ∀ k : Fin 4, attack2Intersect hm EN (C k) = {rcSquareVertices center radius k})
    (v : Fin 4 → Point (ZMod p)) (hv : ∀ k : Fin 4, v k ∈ attack2Intersect hm EN (C k)) :
    recoverRcPickupFromSquare v = center := by
  have hveq : v = rcSquareVertices center radius := by
    funext k
    have hk := hv k
    rw [hrec k, Finset.mem_singleton] at hk
    exact hk
  rw [hveq]
  exact recoverRcPickupFromSquare_eq hp2 center radius

/-- **RS recovers RC's exact take-off location (`main.tex:611`)**: applying
Algorithm 2 directly to `C₅` recovers `(x_{CT}, y_{CT})` under the same
non-degeneracy and no-false-positive conditions as for RV. -/
theorem rs_recovers_rc_takeoff {m p : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m)
    (α : ZMod p) (EN : Fin m → Fin 4 → MaskedVertex p) (P_CT : Point (ZMod p))
    (r : Fin m → Fin 4 → ZMod p) (π : Fin m → Equiv.Perm (Fin 4))
    (hdet : ∀ i : Fin m, attack2Det12 (EN i) (maskLocationRaw p α (EN i) P_CT (r i)) ≠ 0)
    (hno_fp : ∀ Q : Point (ZMod p), Q ≠ P_CT →
      ∃ i : Fin m, Q ∉ attack2CandidateSet (EN i)
        (maskLocationPermuted p α (EN i) P_CT (r i) (π i))) :
    attack2Intersect hm EN
      (fun i ↦ maskLocationPermuted p α (EN i) P_CT (r i) (π i)) = {P_CT} :=
  attack2Intersect_eq_singleton hm EN _ P_CT
    (fun i ↦ mem_attack2CandidateSet_of_det_ne_zero α (EN i) P_CT (r i) (π i) (hdet i))
    hno_fp

/-- RC's Step 4 square-vertex masking `(C₁, C₂, C₃, C₄)` on two distinct pick-up
points `P₁ = (2, 2)` and `P₂ = (3, 2)` (with `R = 1`), whose ENTIRE squares
`S_{RC}` lie inside the SAME quadrant `[1, 4] × [1, 4]`, packaged as a `Cslib`
`EncScheme`. -/
noncomputable def rcPickupInQuadrantScheme :
    EncScheme Bool (Fin 4 → (Fin 4 → (ZMod 524287)ˣ) × Equiv.Perm (Fin 4))
      (Fin 4 → Fin 4 → MaskedLocPair 524287) :=
  have : Fact (Nat.Prime 524287) := ⟨prime_524287⟩
  let center : Bool → Point (ZMod 524287)
    | false => (⟨2, 2⟩ : Point ℕ).map Nat.cast
    | true => (⟨3, 2⟩ : Point ℕ).map Nat.cast
  EncScheme.ofPure
    (uniformOfFintype (Fin 4 → (Fin 4 → (ZMod 524287)ˣ) × Equiv.Perm (Fin 4)))
    (fun k b cIdx ↦
      maskLocationPermuted 524287 ((67 : ℕ) : ZMod 524287) concreteEN
        (rcSquareVertices (center b) 1 cIdx) (fun j ↦ ((k cIdx).1 j : ZMod 524287)) (k cIdx).2)
    (fun _ C ↦ if (⟨2, 1⟩ : Point ℕ).map Nat.cast ∈ attack2CandidateSet concreteEN (C 0)
      then true else false)
    (fun k b ↦ by
      cases b
      · dsimp only
        have h0 := concrete_cand_eq_singleton 1 1
          concrete_check_11.1 concrete_check_11.2 (k 0).1 (k 0).2
        have hvert : rcSquareVertices (center false) 1 0 = (⟨1, 1⟩ : Point ℕ).map Nat.cast := by
          ext <;> simp [center, rcSquareVertices] <;> ring
        have hne : ((⟨2, 1⟩ : Point ℕ).map (Nat.cast : ℕ → ZMod 524287)) ≠
            ((⟨1, 1⟩ : Point ℕ).map Nat.cast) :=
          point_ne_of_nat_x (by omega) (by omega) (by omega)
        simp only [hvert, h0, Finset.mem_singleton, hne, ↓reduceIte]
      · dsimp only
        have h0 := concrete_cand_eq_singleton 2 1
          concrete_check_21.1 concrete_check_21.2 (k 0).1 (k 0).2
        have hvert : rcSquareVertices (center true) 1 0 = (⟨2, 1⟩ : Point ℕ).map Nat.cast := by
          ext <;> simp [center, rcSquareVertices] <;> ring
        simp only [hvert, h0, Finset.mem_singleton, ↓reduceIte])

/-- Every vertex of both RC squares (`center = (2, 2)` and `center = (3, 2)`,
radius `R = 1`) lies inside the SAME quadrant `[1, 4] × [1, 4]`. -/
theorem rcPickup_squares_same_quadrant :
    let Q : Quadrant ℤ := axisRect 1 1 4 4
    (∀ k : Fin 4, PointInQuadrant Q (rcSquareVertices ⟨2, 2⟩ 1 k)) ∧
    (∀ k : Fin 4, PointInQuadrant Q (rcSquareVertices ⟨3, 2⟩ 1 k)) := by
  constructor
  · intro k
    rw [pointInQuadrant_axisRect_iff (by norm_num) (by norm_num)]
    fin_cases k <;> norm_num [rcSquareVertices]
  · intro k
    rw [pointInQuadrant_axisRect_iff (by norm_num) (by norm_num)]
    fin_cases k <;> norm_num [rcSquareVertices]

/-- **Disjoint transcript supports for Claim 2 (`claim:rs-rc-location`)**: two
distinct RC pick-up points `(2, 2)` and `(3, 2)` whose Step 4 squares both lie
entirely inside the SAME quadrant `[1, 4] × [1, 4]` produce completely disjoint
Step 4 ciphertext supports. -/
theorem claim2_refutation_disjoint_support :
    Disjoint (rcPickupInQuadrantScheme.ciphertextDist false).support
      (rcPickupInQuadrantScheme.ciphertextDist true).support := by
  rw [Set.disjoint_left]
  intro C hC0 hC1
  change C ∈ (PMF.bind _ _).support at hC0 hC1
  rw [PMF.mem_support_bind_iff] at hC0 hC1
  obtain ⟨k0, _, hk0⟩ := hC0
  obtain ⟨k1, _, hk1⟩ := hC1
  change C ∈ (PMF.pure _).support at hk0 hk1
  rw [PMF.mem_support_pure_iff] at hk0 hk1
  dsimp only at hk0 hk1
  have hrec0 := concrete_cand_eq_singleton 1 1
    concrete_check_11.1 concrete_check_11.2 (k0 0).1 (k0 0).2
  have hrec1 := concrete_cand_eq_singleton 2 1
    concrete_check_21.1 concrete_check_21.2 (k1 0).1 (k1 0).2
  have hC0_0 : C 0 = maskLocationPermuted 524287 ((67 : ℕ) : ZMod 524287) concreteEN
      ((⟨1, 1⟩ : Point ℕ).map Nat.cast) (fun j ↦ ((k0 0).1 j : ZMod 524287)) (k0 0).2 := by
    have hv : rcSquareVertices ((⟨2, 2⟩ : Point ℕ).map Nat.cast) (1 : ZMod 524287) 0 =
        (⟨1, 1⟩ : Point ℕ).map Nat.cast := by
      ext <;> simp [rcSquareVertices] <;> ring
    have h0 := congrFun hk0 0
    simpa [hv] using h0
  have hC1_0 : C 0 = maskLocationPermuted 524287 ((67 : ℕ) : ZMod 524287) concreteEN
      ((⟨2, 1⟩ : Point ℕ).map Nat.cast) (fun j ↦ ((k1 0).1 j : ZMod 524287)) (k1 0).2 := by
    have hv : rcSquareVertices ((⟨3, 2⟩ : Point ℕ).map Nat.cast) (1 : ZMod 524287) 0 =
        (⟨2, 1⟩ : Point ℕ).map Nat.cast := by
      ext <;> simp [rcSquareVertices] <;> ring
    have h0 := congrFun hk1 0
    simpa [hv] using h0
  rw [← hC0_0] at hrec0
  rw [← hC1_0] at hrec1
  have hset : ({((⟨1, 1⟩ : Point ℕ).map Nat.cast)} : Finset (Point (ZMod 524287))) =
      {((⟨2, 1⟩ : Point ℕ).map Nat.cast)} := hrec0.symm.trans hrec1
  have hmem : ((⟨1, 1⟩ : Point ℕ).map (Nat.cast : ℕ → ZMod 524287)) =
      ((⟨2, 1⟩ : Point ℕ).map Nat.cast) := Finset.singleton_injective hset
  exact point_ne_of_nat_x (by omega) (by omega) (by omega) hmem

/-- Maximal statistical distance `1` between two distinct RC pick-up locations
whose squares lie in the same quadrant (refuting Claim 2, `claim:rs-rc-location`,
`main.tex:138–141`). -/
theorem claim2_refutation_dist_eq_one :
    dist (rcPickupInQuadrantScheme.ciphertextDist false)
      (rcPickupInQuadrantScheme.ciphertextDist true) = 1 :=
  dist_eq_one_of_disjoint_support claim2_refutation_disjoint_support

/-- **Formal refutation of Claim 2 (`claim:rs-rc-location`, `main.tex:138–141`)**:
RS learns strictly more than the quadrant containing RC's square —
`rcPickupInQuadrantScheme` is neither perfectly secret nor
ciphertext-indistinguishable. -/
theorem claim2_refutation_not_perfectlySecret :
    ¬ rcPickupInQuadrantScheme.PerfectlySecret ∧ ¬ rcPickupInQuadrantScheme.CiphertextIndist := by
  have hnci : ¬ rcPickupInQuadrantScheme.CiphertextIndist := by
    intro hci
    have hdist := claim2_refutation_dist_eq_one
    rw [hci false true, dist_self] at hdist
    exact zero_ne_one hdist
  exact ⟨fun hps ↦ hnci ((EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hps), hnci⟩

end Papers.arxiv_2111_05238
