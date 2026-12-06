module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Salin, Dennis Fokin, "Mission
   Impossible: Securing Master Keys", arXiv:2107.00580 (v1), https://arxiv.org/abs/2107.00580.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import Cslib.Crypto.Protocols.SecretSharing.Scheme
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Three-Party Replicated Additive Secret Sharing (`arXiv:2107.00580v1`, Section 3)

This module formalizes the three-party `(2, 3)`-threshold replicated additive secret sharing
example from Section 3 of Salin and Fokin (`main.tex:355-360`, `arXiv:2107.00580v1`), originally
drawn from Cramer–Damgård–Nielsen:

Given a secret `x ∈ ℤ_p` (generalized here to any finite additive commutative group `G` and
specialized to `ZMod p` for prime `p`), three terms `r₁, r₂, r₃` with `x = r₁ + r₂ + r₃` are
distributed as:
- party `P₁` (`0 : Fin 3`) receives `(r₂, r₃)`,
- party `P₂` (`1 : Fin 3`) receives `(r₁, r₃)`,
- party `P₃` (`2 : Fin 3`) receives `(r₁, r₂)`.

Any coalition of at least two parties reconstructs `x` deterministically, while every single
party's share distribution is uniform on `G × G`, independent of `x`, giving perfect posterior
privacy.

## Main definitions

- `Papers.arxiv_2107_00580.threePartyThirdTerm`: third additive term `r₃ = x - r₁ - r₂`.
- `Papers.arxiv_2107_00580.threePartyShare`: the replicated share assignment to `P₁, P₂, P₃`.
- `Papers.arxiv_2107_00580.threePartyReconstruct`: reconstruction from any coalition of size
  `≥ 2`.
- `Papers.arxiv_2107_00580.threePartyAdditiveScheme`: canonical `Cslib` `SecretSharing.Scheme`
  over any finite `AddCommGroup G`.
- `Papers.arxiv_2107_00580.threePartyAdditiveModPScheme`: specialization to `ZMod p` for prime
  `p`.
- `Papers.arxiv_2107_00580.threePartyAdditiveAccessScheme`: lifted `CslibFrontier` `AccessScheme`.

## Main results

- `Papers.arxiv_2107_00580.threePartyAdditive_sum_eq`: `r₁ + r₂ + r₃ = x`.
- `Papers.arxiv_2107_00580.threePartyAdditiveScheme_correct`: reconstruction from any `≥ 2`
  parties.
- `Papers.arxiv_2107_00580.threePartyAdditiveScheme_viewDist_singleton_eq_uniform`: every
  single party observes a uniform distribution independent of the secret.
- `Papers.arxiv_2107_00580.threePartyAdditiveScheme_perfectlyPrivate`: perfect posterior privacy
  against any unauthorized coalition (`|s| ≤ 1`).
- `Papers.arxiv_2107_00580.threePartyAdditiveAccessScheme_access_eq`: equivalence with
  `AccessStructure.threshold (Fin 3) 2`.
- `Papers.arxiv_2107_00580.threePartyAdditiveModP_witness_seven`: non-degenerate concrete witness
  over `ZMod 7`.
-/

public section

namespace Papers.arxiv_2107_00580

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF

section GeneralGroup

variable {G : Type*} [AddCommGroup G]

/-- The third additive term `r₃ = x - r₁ - r₂` completing `r₁ + r₂ + r₃ = x`
(`main.tex:358`). -/
@[nolint defsWithUnderscore]
def threePartyThirdTerm (r : G × G) (x : G) : G :=
  x - r.1 - r.2

/-- The three additive terms sum to the secret: `r₁ + r₂ + r₃ = x` (`main.tex:358`). -/
theorem threePartyAdditive_sum_eq (r : G × G) (x : G) :
    r.1 + r.2 + threePartyThirdTerm r x = x := by
  unfold threePartyThirdTerm
  abel

/-- Replicated share assignment for the three parties `P₁` (`0`), `P₂` (`1`), `P₃` (`2`):
- `P₁` receives `(r₂, r₃)`,
- `P₂` receives `(r₁, r₃)`,
- `P₃` receives `(r₁, r₂)` (`main.tex:360`). -/
@[nolint defsWithUnderscore]
def threePartyShare (r : G × G) (x : G) : Fin 3 → G × G
  | ⟨0, _⟩ => (r.2, threePartyThirdTerm r x)
  | ⟨1, _⟩ => (r.1, threePartyThirdTerm r x)
  | ⟨2, _⟩ => (r.1, r.2)

@[simp]
theorem threePartyShare_zero (r : G × G) (x : G) :
    threePartyShare r x 0 = (r.2, threePartyThirdTerm r x) := by
  rfl

@[simp]
theorem threePartyShare_one (r : G × G) (x : G) :
    threePartyShare r x 1 = (r.1, threePartyThirdTerm r x) := by
  rfl

@[simp]
theorem threePartyShare_two (r : G × G) (x : G) :
    threePartyShare r x 2 = (r.1, r.2) := by
  rfl

/-- Deterministic reconstruction of `x = r₁ + r₂ + r₃` from any coalition `s ⊆ Fin 3` containing
at least two parties (`main.tex:360`). -/
@[nolint defsWithUnderscore]
def threePartyReconstruct (s : Finset (Fin 3)) (σ : s → G × G) : G :=
  if h0 : (0 : Fin 3) ∈ s then
    if h1 : (1 : Fin 3) ∈ s then
      (σ ⟨1, h1⟩).1 + (σ ⟨0, h0⟩).1 + (σ ⟨0, h0⟩).2
    else if h2 : (2 : Fin 3) ∈ s then
      (σ ⟨2, h2⟩).1 + (σ ⟨0, h0⟩).1 + (σ ⟨0, h0⟩).2
    else 0
  else if h1 : (1 : Fin 3) ∈ s then
    if h2 : (2 : Fin 3) ∈ s then
      (σ ⟨1, h1⟩).1 + (σ ⟨2, h2⟩).2 + (σ ⟨1, h1⟩).2
    else 0
  else 0

private theorem exists_pair_of_two_le_card {s : Finset (Fin 3)} (hs : 2 ≤ s.card) :
    ((0 : Fin 3) ∈ s ∧ (1 : Fin 3) ∈ s) ∨
      ((0 : Fin 3) ∈ s ∧ (2 : Fin 3) ∈ s) ∨
      ((1 : Fin 3) ∈ s ∧ (2 : Fin 3) ∈ s) := by
  by_contra h
  have hsub : s ⊆ {0, 1, 2} := fun x _ => by fin_cases x <;> simp
  by_cases h0 : (0 : Fin 3) ∈ s
  · have h1 : (1 : Fin 3) ∉ s := fun h1 => h (Or.inl ⟨h0, h1⟩)
    have h2 : (2 : Fin 3) ∉ s := fun h2 => h (Or.inr (Or.inl ⟨h0, h2⟩))
    have hle : s ⊆ {0} := fun x hx => by
      fin_cases x
      · simp
      · exact (h1 hx).elim
      · exact (h2 hx).elim
    have hcard : s.card ≤ 1 := (Finset.card_le_card hle).trans (by simp)
    omega
  · by_cases h1 : (1 : Fin 3) ∈ s
    · have h2 : (2 : Fin 3) ∉ s := fun h2 => h (Or.inr (Or.inr ⟨h1, h2⟩))
      have hle : s ⊆ {1} := fun x hx => by
        fin_cases x
        · exact (h0 hx).elim
        · simp
        · exact (h2 hx).elim
      have hcard : s.card ≤ 1 := (Finset.card_le_card hle).trans (by simp)
      omega
    · have hle : s ⊆ {2} := fun x hx => by
        fin_cases x
        · exact (h0 hx).elim
        · exact (h1 hx).elim
        · simp
      have hcard : s.card ≤ 1 := (Finset.card_le_card hle).trans (by simp)
      omega

/-- Any coalition of at least two parties reconstructs the secret `x` from its shares
(`main.tex:360`). -/
theorem threePartyReconstruct_share_eq (r : G × G) (x : G) {s : Finset (Fin 3)}
    (hs : 2 ≤ s.card) :
    threePartyReconstruct s (fun i => threePartyShare r x i) = x := by
  unfold threePartyReconstruct
  rcases exists_pair_of_two_le_card hs with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · simp only [h0, h1, ↓reduceDIte, threePartyShare_zero, threePartyShare_one]
    exact threePartyAdditive_sum_eq r x
  · by_cases h1 : (1 : Fin 3) ∈ s
    · simp only [h0, h1, ↓reduceDIte, threePartyShare_zero, threePartyShare_one]
      exact threePartyAdditive_sum_eq r x
    · simp only [h0, h1, h2, ↓reduceDIte, threePartyShare_zero, threePartyShare_two]
      exact threePartyAdditive_sum_eq r x
  · by_cases h0 : (0 : Fin 3) ∈ s
    · simp only [h0, h1, ↓reduceDIte, threePartyShare_zero, threePartyShare_one]
      exact threePartyAdditive_sum_eq r x
    · simp only [h0, h1, h2, ↓reduceDIte, threePartyShare_one, threePartyShare_two]
      exact threePartyAdditive_sum_eq r x

private def singlePartyShareEquiv (i : Fin 3) (x : G) : (G × G) ≃ (G × G) :=
  match i with
  | ⟨0, _⟩ =>
    { toFun := fun r ↦ (r.2, x - r.1 - r.2)
      invFun := fun v ↦ (x - v.1 - v.2, v.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; abel) rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; abel) }
  | ⟨1, _⟩ =>
    { toFun := fun r ↦ (r.1, x - r.1 - r.2)
      invFun := fun v ↦ (v.1, x - v.1 - v.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; abel)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp; abel) }
  | ⟨2, _⟩ => Equiv.refl (G × G)

private theorem singlePartyShareEquiv_apply (i : Fin 3) (x : G) (r : G × G) :
    singlePartyShareEquiv i x r = threePartyShare r x i := by
  fin_cases i <;> rfl

private def singletonViewEquiv (i : Fin 3) :
    (G × G) ≃ (({i} : Finset (Fin 3)) → G × G) where
  toFun v _ := v
  invFun f := f ⟨i, Finset.mem_singleton_self i⟩
  left_inv _ := rfl
  right_inv f := by
    funext ⟨j, hj⟩
    have hji : j = i := Finset.mem_singleton.mp hj
    subst hji
    rfl

section FiniteGroup

variable [Fintype G]

/-- Under uniform randomness `(r₁, r₂) ∈ G × G`, every single party `i : Fin 3` observes a
uniform view distribution on `({i} → G × G)`, independent of the secret `x` (`main.tex:360`). -/
theorem threePartyShare_viewDist_singleton_eq_uniform (i : Fin 3) (x : G) :
    viewDistOf (uniformOfFintype (G × G)) threePartyShare ({i} : Finset (Fin 3)) x =
      uniformOfFintype (({i} : Finset (Fin 3)) → G × G) := by
  have hfun :
      (fun r : G × G ↦ (fun j : ({i} : Finset (Fin 3)) ↦ threePartyShare r x j)) =
        ((singlePartyShareEquiv i x).trans (singletonViewEquiv i)) := by
    funext r
    funext ⟨j, hj⟩
    rcases Finset.mem_singleton.mp hj with rfl
    simpa [singletonViewEquiv] using (singlePartyShareEquiv_apply j x r).symm
  have hmap :
      PMF.map (fun r : G × G ↦ (fun j : ({i} : Finset (Fin 3)) ↦ threePartyShare r x j))
          (uniformOfFintype (G × G)) =
        PMF.map ((singlePartyShareEquiv i x).trans (singletonViewEquiv i))
          (uniformOfFintype (G × G)) := by
    rw [hfun]
  exact hmap.trans
    (uniformOfFintype_map_equiv ((singlePartyShareEquiv i x).trans (singletonViewEquiv i)))

private theorem threePartyShare_view_indist (s : Finset (Fin 3)) (hs : ¬ 2 ≤ s.card)
    (x₀ x₁ : G) :
    viewDistOf (uniformOfFintype (G × G)) threePartyShare s x₀ =
      viewDistOf (uniformOfFintype (G × G)) threePartyShare s x₁ := by
  have hle : s.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hs)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hemp : s = ∅ := Finset.card_eq_zero.mp h0
    subst hemp
    exact congrArg (fun f ↦ PMF.map f (uniformOfFintype (G × G))) (by
      funext r
      funext ⟨j, hj⟩
      exact (Finset.notMem_empty j hj).elim)
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rw [threePartyShare_viewDist_singleton_eq_uniform i x₀,
      threePartyShare_viewDist_singleton_eq_uniform i x₁]

end FiniteGroup

end GeneralGroup

section ExplicitGroup

variable (G : Type*) [AddCommGroup G] [Fintype G]

/-- The three-party `(2, 3)`-threshold replicated additive secret sharing scheme over any finite
additive commutative group `G` (`main.tex:355-360`), instantiated as an upstream
`Cslib.Crypto.Protocols.SecretSharing.Scheme`. -/
@[nolint defsWithUnderscore]
noncomputable def threePartyAdditiveScheme :
    Scheme G (G × G) (Fin 3) (G × G) where
  gen := uniformOfFintype (G × G)
  share := threePartyShare
  reconstruct := threePartyReconstruct
  authorized s := 2 ≤ s.card
  authorized_mono _ _ hst hs := le_trans hs (Finset.card_le_card hst)
  correct r x _ hs := threePartyReconstruct_share_eq r x hs
  view_indist := threePartyShare_view_indist

/-- Authorization in `threePartyAdditiveScheme` holds iff the coalition contains at least two
parties (`main.tex:360`). -/
@[simp]
theorem threePartyAdditiveScheme_authorized_iff (s : Finset (Fin 3)) :
    (threePartyAdditiveScheme G).authorized s ↔ 2 ≤ s.card := by
  rfl

/-- Perfect posterior privacy of the three-party replicated additive scheme: conditioning on any
single party's share (or empty coalition) leaves the prior over secrets unchanged
(`main.tex:360`). -/
theorem threePartyAdditiveScheme_perfectlyPrivate :
    (threePartyAdditiveScheme G).PerfectlyPrivate :=
  (threePartyAdditiveScheme G).perfectlyPrivate

/-- Lift of `threePartyAdditiveScheme` into `CslibFrontier`'s `AccessScheme` interface with
threshold access structure `2 ≤ s.card`. -/
@[nolint defsWithUnderscore]
noncomputable def threePartyAdditiveAccessScheme :
    AccessScheme G (G × G) (Fin 3) (fun _ ↦ G × G) :=
  AccessScheme.ofCslibScheme (threePartyAdditiveScheme G)

/-- The access structure of `threePartyAdditiveAccessScheme` is the `2`-threshold access
structure on `Fin 3`. -/
theorem threePartyAdditiveAccessScheme_access_eq :
    (threePartyAdditiveAccessScheme G).access = AccessStructure.threshold (Fin 3) 2 := by
  ext s
  rfl

end ExplicitGroup

section ImplicitGroup

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Correctness of the three-party replicated additive scheme: every coalition of at least two
parties reconstructs `x` (`main.tex:360`). -/
theorem threePartyAdditiveScheme_correct (r : G × G) (x : G) {s : Finset (Fin 3)}
    (hs : 2 ≤ s.card) :
    (threePartyAdditiveScheme G).reconstruct s
      ((threePartyAdditiveScheme G).view s r x) = x :=
  (threePartyAdditiveScheme G).reconstruct_view_eq_secret r x hs

/-- Every single party's share view in `threePartyAdditiveScheme` is uniformly distributed and
independent of the secret `x` (`main.tex:360`). -/
theorem threePartyAdditiveScheme_viewDist_singleton_eq_uniform (i : Fin 3) (x : G) :
    (threePartyAdditiveScheme G).viewDist ({i} : Finset (Fin 3)) x =
      uniformOfFintype (({i} : Finset (Fin 3)) → G × G) :=
  threePartyShare_viewDist_singleton_eq_uniform i x

end ImplicitGroup

section ZModPrime

/-- The three-party `(2, 3)`-threshold replicated additive secret sharing scheme over `ℤ_p`
for prime `p`, matching Section 3 of `arXiv:2107.00580v1` (`main.tex:356-360`). -/
@[nolint defsWithUnderscore]
noncomputable def threePartyAdditiveModPScheme (p : ℕ) [Fact p.Prime] :
    Scheme (ZMod p) (ZMod p × ZMod p) (Fin 3) (ZMod p × ZMod p) :=
  threePartyAdditiveScheme (ZMod p)

/-- Correctness over `ℤ_p` (`p` prime): any two or more parties reconstruct `x ∈ ℤ_p`
(`main.tex:356-360`). -/
theorem threePartyAdditiveModPScheme_correct (p : ℕ) [Fact p.Prime]
    (r : ZMod p × ZMod p) (x : ZMod p) {s : Finset (Fin 3)} (hs : 2 ≤ s.card) :
    (threePartyAdditiveModPScheme p).reconstruct s
      ((threePartyAdditiveModPScheme p).view s r x) = x :=
  threePartyAdditiveScheme_correct r x hs

/-- Authorization in `threePartyAdditiveModPScheme` holds iff the coalition has size at least
two (`main.tex:360`). -/
@[simp]
theorem threePartyAdditiveModPScheme_authorized_iff (p : ℕ) [Fact p.Prime]
    (s : Finset (Fin 3)) :
    (threePartyAdditiveModPScheme p).authorized s ↔ 2 ≤ s.card := by
  rfl

/-- Every single party's view in `threePartyAdditiveModPScheme` is uniformly distributed and
independent of the secret `x ∈ ℤ_p` (`main.tex:360`). -/
theorem threePartyAdditiveModPScheme_viewDist_singleton_eq_uniform (p : ℕ) [Fact p.Prime]
    (i : Fin 3) (x : ZMod p) :
    (threePartyAdditiveModPScheme p).viewDist ({i} : Finset (Fin 3)) x =
      uniformOfFintype (({i} : Finset (Fin 3)) → ZMod p × ZMod p) :=
  threePartyAdditiveScheme_viewDist_singleton_eq_uniform i x

/-- Privacy over `ℤ_p` (`p` prime): no single party can determine `x ∈ ℤ_p`, as its posterior
distribution over secrets equals the prior (`main.tex:360`). -/
theorem threePartyAdditiveModPScheme_perfectlyPrivate (p : ℕ) [Fact p.Prime] :
    (threePartyAdditiveModPScheme p).PerfectlyPrivate :=
  threePartyAdditiveScheme_perfectlyPrivate (ZMod p)

/-- Non-degenerate ground witness over `ℤ_7` (`p = 7`, secret `x = 5`, randomness `(2, 4)`,
so `r₃ = 6` and `2 + 4 + 6 = 5` in `ℤ_7`): every two-party coalition reconstructs `5`, while
every single party is unauthorized. -/
theorem threePartyAdditiveModP_witness_seven :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let r : ZMod 7 × ZMod 7 := (2, 4)
    let x : ZMod 7 := 5
    r.1 + r.2 + threePartyThirdTerm r x = x ∧
      (threePartyAdditiveModPScheme 7).reconstruct {0, 1}
        ((threePartyAdditiveModPScheme 7).view {0, 1} r x) = x ∧
      (threePartyAdditiveModPScheme 7).reconstruct {0, 2}
        ((threePartyAdditiveModPScheme 7).view {0, 2} r x) = x ∧
      (threePartyAdditiveModPScheme 7).reconstruct {1, 2}
        ((threePartyAdditiveModPScheme 7).view {1, 2} r x) = x ∧
      ¬ (threePartyAdditiveModPScheme 7).authorized {0} ∧
      ¬ (threePartyAdditiveModPScheme 7).authorized {1} ∧
      ¬ (threePartyAdditiveModPScheme 7).authorized {2} := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨threePartyAdditive_sum_eq (2, 4) 5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact threePartyAdditiveModPScheme_correct 7 (2, 4) 5 (by decide)
  · exact threePartyAdditiveModPScheme_correct 7 (2, 4) 5 (by decide)
  · exact threePartyAdditiveModPScheme_correct 7 (2, 4) 5 (by decide)
  · simp
  · simp
  · simp

end ZModPrime

end Papers.arxiv_2107_00580
