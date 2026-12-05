module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Noncommutative
   Henselizations", arXiv:2101.08098 (v1), https://arxiv.org/abs/2101.08098. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08098.CoprimePolynomials
public import Papers.arxiv_2101_08098.Pairs

import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Henselian Pairs, Unique Factorization Pairs, and Complete Filtrations

This module formalizes Subsections 2.9, 2.10, 2.11, 2.12, and 3.2 of Masood Aryapoor,
*Noncommutative Henselizations* (`arXiv:2101.08098v1`):

1. **Filtration topologies: separatedness and completeness** (Subsection 2.9):
   `PairFiltration.IsSeparated` ($\bigcap_{n} I_n = \{0\}$), `PairFiltration.IsCauchy`,
   `PairFiltration.Tendsto`, `PairFiltration.IsComplete`, and uniqueness of limits.
2. **Unique factorization pairs (UFP)** (Subsection 2.10): `IsLeftUFP`, `IsRightUFP`, and
   `IsUFP` asserting uniqueness of monic factorizations lifting left/right coprime factorizations
   over $A/I$.
3. **Henselian pairs** (Subsection 2.11): `IsJacobsonPair` ($I \le \mathrm{rad}(A)$),
   `IsLeftHenselianPair`, `IsRightHenselianPair`, and `IsHenselianPair`, opposite-ring duality,
   equivalence of left and right Henselian when $A/I$ is commutative, and quotient lifting.
4. **Uniqueness of lifting for perfect Jacobson pairs** (Subsection 3.2, Proposition 3.1):
   `IsPerfectPair.isUFP_of_isJacobsonPair` proving every perfect Jacobson pair is a UFP.
5. **Sufficient filtration criterion for left Henselian pairs** (Subsection 2.12, Theorem 2.7):
   `PairFiltration.isLeftHenselianPair` proving that if $(A, I)$ is $\mathcal{F}$-commutative,
   $\mathcal{F}$-separated, and $\mathcal{F}$-complete with $I_n [A, A] \subseteq I_{n+1}$ and
   $I_n^2 \subseteq I_{n+1}$, then $(A, I)$ is left Henselian (together with its dual right
   Henselian theorem).

## Main declarations

* `Papers.«arxiv-2101.08098».PairFiltration.IsSeparated`,
  `Papers.«arxiv-2101.08098».PairFiltration.IsComplete`: separatedness and sequential completeness
  for the $\mathcal{F}$-topology.
* `Papers.«arxiv-2101.08098».IsLeftUFP`, `Papers.«arxiv-2101.08098».IsRightUFP`,
  `Papers.«arxiv-2101.08098».IsUFP`: left, right, and two-sided unique factorization pairs.
* `Papers.«arxiv-2101.08098».IsJacobsonPair`, `Papers.«arxiv-2101.08098».IsLeftHenselianPair`,
  `Papers.«arxiv-2101.08098».IsRightHenselianPair`, `Papers.«arxiv-2101.08098».IsHenselianPair`:
  Jacobson pairs and left/right/two-sided Henselian pairs.
* `Papers.«arxiv-2101.08098».IsPerfectPair.isUFP_of_isJacobsonPair`: every perfect Jacobson pair
  is a UFP (Proposition 3.1).
* `Papers.«arxiv-2101.08098».PairFiltration.isLeftHenselianPair`,
  `Papers.«arxiv-2101.08098».PairFiltration.isRightHenselianPair`: complete
  $\mathcal{F}$-commutative pairs with $I_n [A, A] \subseteq I_{n+1}$ and $I_n^2 \subseteq I_{n+1}$
  are left Henselian (Theorem 2.7, and symmetrically right Henselian).

## Source correspondence

* `Noncommutative_Henselization_Masood_Arxiv.tex`
  (`arXiv:2101.08098v1`):
  - Subsection 2.9: `PairFiltration.IsSeparated`, `PairFiltration.IsCauchy`,
    `PairFiltration.Tendsto`, `PairFiltration.IsComplete`.
  - Subsection 2.10: `IsLeftUFP`, `IsRightUFP`, `IsUFP`.
  - Subsection 2.11: `IsJacobsonPair`, `IsLeftHenselianPair`, `IsRightHenselianPair`,
    `IsHenselianPair`, `isLeftHenselianPair_iff_isRightHenselianPair_of_commQuot`.
  - Subsection 2.12 (`\label{HenselianRings}`): `PairFiltration.isLeftHenselianPair`,
    `PairFiltration.isRightHenselianPair`.
  - Subsection 3.2 (`\label{uniquenesslifting}`): `IsPerfectPair.isLeftUFP_of_isJacobsonPair`,
    `IsPerfectPair.isRightUFP_of_isJacobsonPair`, `IsPerfectPair.isUFP_of_isJacobsonPair`.
-/

@[expose] public section

namespace Papers.arxiv_2101_08098

open Polynomial MulOpposite

/-! ### 1. Topologies defined by filtrations (Subsection 2.9) -/

section FiltrationTopology

variable {A : Type*} [Ring A] {I : Ideal A}

/-- A pair `(A, I)` is *separated with respect to* `F` (`F`-separated / Hausdorff) if
`⋂_{n} F n = {0}`. -/
def PairFiltration.IsSeparated (F : PairFiltration A I) : Prop :=
  (⨅ n : ℕ, F n) = ⊥

/-- Unfolding equation for `PairFiltration.IsSeparated`. -/
theorem PairFiltration.isSeparated_def (F : PairFiltration A I) :
    F.IsSeparated = ((⨅ n : ℕ, F n) = ⊥) :=
  rfl

/-- A sequence `u : ℕ → A` is *Cauchy with respect to* `F` if for every `k : ℕ`, `u m - u n ∈ F k`
for all sufficiently large `m, n`. -/
def PairFiltration.IsCauchy (F : PairFiltration A I) (u : ℕ → A) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, u m - u n ∈ F k

/-- A sequence `u : ℕ → A` *converges to* `l : A` in the `F`-topology if for every `k : ℕ`,
`u n - l ∈ F k` for all sufficiently large `n`. -/
def PairFiltration.Tendsto (F : PairFiltration A I) (u : ℕ → A) (l : A) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, u n - l ∈ F k

/-- A pair `(A, I)` is *complete with respect to* `F` (`F`-complete) if every `F`-Cauchy
sequence in `A` converges in `A`. -/
def PairFiltration.IsComplete (F : PairFiltration A I) : Prop :=
  ∀ u : ℕ → A, F.IsCauchy u → ∃ l : A, F.Tendsto u l

/-- If `F` is separated, limits in the `F`-topology are unique. -/
theorem PairFiltration.tendsto_unique {F : PairFiltration A I} (hsep : F.IsSeparated)
    {u : ℕ → A} {l₁ l₂ : A} (hl₁ : F.Tendsto u l₁) (hl₂ : F.Tendsto u l₂) :
    l₁ = l₂ := by
  have hsub : l₁ - l₂ ∈ ⨅ k : ℕ, F k := by
    refine Ideal.mem_iInf.mpr fun k ↦ ?_
    obtain ⟨N₁, hN₁⟩ := hl₁ k
    obtain ⟨N₂, hN₂⟩ := hl₂ k
    let N := max N₁ N₂
    have h1 : u N - l₁ ∈ F k := hN₁ N (le_max_left N₁ N₂)
    have h2 : u N - l₂ ∈ F k := hN₂ N (le_max_right N₁ N₂)
    have heq : l₁ - l₂ = (u N - l₂) - (u N - l₁) := by abel
    rw [heq]
    exact (F k).sub_mem h2 h1
  rw [hsep, Ideal.mem_bot, sub_eq_zero] at hsub
  exact hsub

end FiltrationTopology

/-! ### 2. Unique factorization pairs and Henselian pairs (Subsections 2.10–2.11) -/

section HenselianDefs

/-- A pair `(A, I)` is a *left unique factorization pair* (LUFP) if for every monic polynomial
`F : A[X]` and left coprime monic factorization `F̄ = f₁ * f₂` over `A ⧸ I`, there is at most one
pair of monic polynomials `(F₁, F₂)` over `A` with `F = F₁ * F₂`, `F̄₁ = f₁`, and `F̄₂ = f₂`. -/
def IsLeftUFP (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] : Prop :=
  ∀ (F : A[X]), F.Monic →
    ∀ (f₁ f₂ : (A ⧸ I)[X]), f₁.Monic → f₂.Monic → IsLeftCoprime f₁ f₂ →
      F.map (Ideal.Quotient.mk I) = f₁ * f₂ →
    ∀ (F₁ F₂ G₁ G₂ : A[X]), F₁.Monic → F₂.Monic → G₁.Monic → G₂.Monic →
      F = F₁ * F₂ → F = G₁ * G₂ →
      F₁.map (Ideal.Quotient.mk I) = f₁ → F₂.map (Ideal.Quotient.mk I) = f₂ →
      G₁.map (Ideal.Quotient.mk I) = f₁ → G₂.map (Ideal.Quotient.mk I) = f₂ →
      F₁ = G₁ ∧ F₂ = G₂

/-- A pair `(A, I)` is a *right unique factorization pair* (RUFP) if for every monic polynomial
`F : A[X]` and right coprime monic factorization `F̄ = f₁ * f₂` over `A ⧸ I`, there is at most
one pair of monic polynomials `(F₁, F₂)` over `A` with `F = F₁ * F₂`, `F̄₁ = f₁`, and
`F̄₂ = f₂`. -/
def IsRightUFP (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] : Prop :=
  ∀ (F : A[X]), F.Monic →
    ∀ (f₁ f₂ : (A ⧸ I)[X]), f₁.Monic → f₂.Monic → IsRightCoprime f₁ f₂ →
      F.map (Ideal.Quotient.mk I) = f₁ * f₂ →
    ∀ (F₁ F₂ G₁ G₂ : A[X]), F₁.Monic → F₂.Monic → G₁.Monic → G₂.Monic →
      F = F₁ * F₂ → F = G₁ * G₂ →
      F₁.map (Ideal.Quotient.mk I) = f₁ → F₂.map (Ideal.Quotient.mk I) = f₂ →
      G₁.map (Ideal.Quotient.mk I) = f₁ → G₂.map (Ideal.Quotient.mk I) = f₂ →
      F₁ = G₁ ∧ F₂ = G₂

/-- A pair `(A, I)` is a *unique factorization pair* (UFP) if it is both an LUFP and an RUFP. -/
def IsUFP (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] : Prop :=
  IsLeftUFP A I ∧ IsRightUFP A I

/-- A pair `(A, I)` is a *Jacobson pair* if `I ≤ Ring.jacobson A`. -/
def IsJacobsonPair (A : Type*) [Ring A] (I : Ideal A) : Prop :=
  I ≤ Ring.jacobson A

/-- A pair `(A, I)` is *left Henselian* if `(A, I)` is a Jacobson pair and every left coprime
monic factorization `F̄ = f₁ * f₂` over `A ⧸ I` of a monic polynomial `F : A[X]` lifts uniquely
to a monic factorization `F = F₁ * F₂` in `A[X]`. -/
def IsLeftHenselianPair (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] : Prop :=
  IsJacobsonPair A I ∧
    ∀ (F : A[X]), F.Monic →
      ∀ (f₁ f₂ : (A ⧸ I)[X]), f₁.Monic → f₂.Monic → IsLeftCoprime f₁ f₂ →
        F.map (Ideal.Quotient.mk I) = f₁ * f₂ →
      ∃! p : A[X] × A[X],
        p.1.Monic ∧ p.2.Monic ∧ F = p.1 * p.2 ∧
          p.1.map (Ideal.Quotient.mk I) = f₁ ∧ p.2.map (Ideal.Quotient.mk I) = f₂

/-- A pair `(A, I)` is *right Henselian* if `(A, I)` is a Jacobson pair and every right coprime
monic factorization `F̄ = f₁ * f₂` over `A ⧸ I` of a monic polynomial `F : A[X]` lifts uniquely
to a monic factorization `F = F₁ * F₂` in `A[X]`. -/
def IsRightHenselianPair (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] : Prop :=
  IsJacobsonPair A I ∧
    ∀ (F : A[X]), F.Monic →
      ∀ (f₁ f₂ : (A ⧸ I)[X]), f₁.Monic → f₂.Monic → IsRightCoprime f₁ f₂ →
        F.map (Ideal.Quotient.mk I) = f₁ * f₂ →
      ∃! p : A[X] × A[X],
        p.1.Monic ∧ p.2.Monic ∧ F = p.1 * p.2 ∧
          p.1.map (Ideal.Quotient.mk I) = f₁ ∧ p.2.map (Ideal.Quotient.mk I) = f₂

/-- A pair `(A, I)` is *Henselian* if it is both left Henselian and right Henselian. -/
def IsHenselianPair (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] : Prop :=
  IsLeftHenselianPair A I ∧ IsRightHenselianPair A I

/-- Every left Henselian pair is a left unique factorization pair. -/
theorem IsLeftHenselianPair.isLeftUFP {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (h : IsLeftHenselianPair A I) : IsLeftUFP A I := by
  intro F hF f₁ f₂ hf₁ hf₂ hcop hbar F₁ F₂ G₁ G₂ hF₁ hF₂ hG₁ hG₂ hF12 hG12 hF₁b hF₂b hG₁b hG₂b
  obtain ⟨_, _, huniq⟩ := h.2 F hF f₁ f₂ hf₁ hf₂ hcop hbar
  have h1 : (F₁, F₂) = (G₁, G₂) :=
    (huniq (F₁, F₂) ⟨hF₁, hF₂, hF12, hF₁b, hF₂b⟩).trans
      (huniq (G₁, G₂) ⟨hG₁, hG₂, hG12, hG₁b, hG₂b⟩).symm
  exact ⟨congr_arg Prod.fst h1, congr_arg Prod.snd h1⟩

/-- Every right Henselian pair is a right unique factorization pair. -/
theorem IsRightHenselianPair.isRightUFP {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (h : IsRightHenselianPair A I) : IsRightUFP A I := by
  intro F hF f₁ f₂ hf₁ hf₂ hcop hbar F₁ F₂ G₁ G₂ hF₁ hF₂ hG₁ hG₂ hF12 hG12 hF₁b hF₂b hG₁b hG₂b
  obtain ⟨_, _, huniq⟩ := h.2 F hF f₁ f₂ hf₁ hf₂ hcop hbar
  have h1 : (F₁, F₂) = (G₁, G₂) :=
    (huniq (F₁, F₂) ⟨hF₁, hF₂, hF12, hF₁b, hF₂b⟩).trans
      (huniq (G₁, G₂) ⟨hG₁, hG₂, hG12, hG₁b, hG₂b⟩).symm
  exact ⟨congr_arg Prod.fst h1, congr_arg Prod.snd h1⟩

/-- Every Henselian pair is a unique factorization pair. -/
theorem IsHenselianPair.isUFP {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (h : IsHenselianPair A I) : IsUFP A I :=
  ⟨h.1.isLeftUFP, h.2.isRightUFP⟩

/-- Opposite-ring duality for right UFP: `(A, I)` is a right UFP if and only if
`(Aᵐᵒᵖ, I.toTwoSided.op.asIdeal)` is a left UFP. -/
theorem isRightUFP_iff_mulOpposite (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    IsRightUFP A I ↔ IsLeftUFP Aᵐᵒᵖ I.toTwoSided.op.asIdeal := by
  let J : Ideal Aᵐᵒᵖ := I.toTwoSided.op.asIdeal
  let e : (A ⧸ I)ᵐᵒᵖ ≃+* Aᵐᵒᵖ ⧸ J := quotientMulOppositeRingEquiv I
  constructor
  · intro hR F' hF' f₁' f₂' hf₁' hf₂' hcop' hbar' F₁' F₂' G₁' G₂' hF₁' hF₂' hG₁' hG₂'
      hF12' hG12' hF₁b' hF₂b' hG₁b' hG₂b'
    let F : A[X] := unop ((mulOppositeRingEquiv A).symm F')
    let F₁ : A[X] := unop ((mulOppositeRingEquiv A).symm F₂')
    let F₂ : A[X] := unop ((mulOppositeRingEquiv A).symm F₁')
    let G₁ : A[X] := unop ((mulOppositeRingEquiv A).symm G₂')
    let G₂ : A[X] := unop ((mulOppositeRingEquiv A).symm G₁')
    let eHom : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J := e.toRingHom
    let eSymmHom : Aᵐᵒᵖ ⧸ J →+* (A ⧸ I)ᵐᵒᵖ := e.symm.toRingHom
    have heHom_inj : Function.Injective eHom := e.injective
    let f₁ : (A ⧸ I)[X] := unop ((mulOppositeRingEquiv (A ⧸ I)).symm (f₂'.map eSymmHom))
    let f₂ : (A ⧸ I)[X] := unop ((mulOppositeRingEquiv (A ⧸ I)).symm (f₁'.map eSymmHom))
    have hF_op : mulOppositeRingEquiv A (op F) = F' := by simp [F]
    have hF₁_op : mulOppositeRingEquiv A (op F₁) = F₂' := by simp [F₁]
    have hF₂_op : mulOppositeRingEquiv A (op F₂) = F₁' := by simp [F₂]
    have hG₁_op : mulOppositeRingEquiv A (op G₁) = G₂' := by simp [G₁]
    have hG₂_op : mulOppositeRingEquiv A (op G₂) = G₁' := by simp [G₂]
    have hf₁_op : (mulOppositeRingEquiv (A ⧸ I) (op f₁)).map eHom = f₂' := by
      simp [f₁, eHom, eSymmHom, Polynomial.map_map]
    have hf₂_op : (mulOppositeRingEquiv (A ⧸ I) (op f₂)).map eHom = f₁' := by
      simp [f₂, eHom, eSymmHom, Polynomial.map_map]
    have hF : F.Monic := monic_mulOppositeRingEquiv_iff.mp (by simpa [hF_op] using hF')
    have hF₁ : F₁.Monic := monic_mulOppositeRingEquiv_iff.mp (by simpa [hF₁_op] using hF₂')
    have hF₂ : F₂.Monic := monic_mulOppositeRingEquiv_iff.mp (by simpa [hF₂_op] using hF₁')
    have hG₁ : G₁.Monic := monic_mulOppositeRingEquiv_iff.mp (by simpa [hG₁_op] using hG₂')
    have hG₂ : G₂.Monic := monic_mulOppositeRingEquiv_iff.mp (by simpa [hG₂_op] using hG₁')
    have hf₁ : f₁.Monic := by
      apply monic_mulOppositeRingEquiv_iff.mp
      simpa [f₁] using hf₂'.map eSymmHom
    have hf₂ : f₂.Monic := by
      apply monic_mulOppositeRingEquiv_iff.mp
      simpa [f₂] using hf₁'.map eSymmHom
    have hcop : IsRightCoprime f₁ f₂ := by
      rw [isRightCoprime_iff_mulOpposite, ← isLeftCoprime_map_ringEquiv_iff e]
      change IsLeftCoprime ((mulOppositeRingEquiv (A ⧸ I) (op f₁)).map eHom)
        ((mulOppositeRingEquiv (A ⧸ I) (op f₂)).map eHom)
      rw [hf₁_op, hf₂_op]
      exact hcop'.symm
    have hbar : F.map (Ideal.Quotient.mk I) = f₁ * f₂ := by
      apply op_injective
      apply (mulOppositeRingEquiv (A ⧸ I)).injective
      apply Polynomial.map_injective eHom heHom_inj
      change (mulOppositeRingEquiv (A ⧸ I) (op (F.map (Ideal.Quotient.mk I)))).map (e : _ →+* _) =
        (mulOppositeRingEquiv (A ⧸ I) (op (f₁ * f₂))).map eHom
      rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF_op, hbar', op_mul, map_mul,
        Polynomial.map_mul, hf₁_op, hf₂_op]
    have hF12 : F = F₁ * F₂ := by
      apply op_injective
      apply (mulOppositeRingEquiv A).injective
      rw [hF_op, op_mul, map_mul, hF₁_op, hF₂_op, hF12']
    have hG12 : F = G₁ * G₂ := by
      apply op_injective
      apply (mulOppositeRingEquiv A).injective
      rw [hF_op, op_mul, map_mul, hG₁_op, hG₂_op, hG12']
    have hF₁b : F₁.map (Ideal.Quotient.mk I) = f₁ := by
      apply op_injective
      apply (mulOppositeRingEquiv (A ⧸ I)).injective
      apply Polynomial.map_injective eHom heHom_inj
      change (mulOppositeRingEquiv (A ⧸ I) (op (F₁.map (Ideal.Quotient.mk I)))).map (e : _ →+* _) =
        (mulOppositeRingEquiv (A ⧸ I) (op f₁)).map eHom
      rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF₁_op, hF₂b', hf₁_op]
    have hF₂b : F₂.map (Ideal.Quotient.mk I) = f₂ := by
      apply op_injective
      apply (mulOppositeRingEquiv (A ⧸ I)).injective
      apply Polynomial.map_injective eHom heHom_inj
      change (mulOppositeRingEquiv (A ⧸ I) (op (F₂.map (Ideal.Quotient.mk I)))).map (e : _ →+* _) =
        (mulOppositeRingEquiv (A ⧸ I) (op f₂)).map eHom
      rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF₂_op, hF₁b', hf₂_op]
    have hG₁b : G₁.map (Ideal.Quotient.mk I) = f₁ := by
      apply op_injective
      apply (mulOppositeRingEquiv (A ⧸ I)).injective
      apply Polynomial.map_injective eHom heHom_inj
      change (mulOppositeRingEquiv (A ⧸ I) (op (G₁.map (Ideal.Quotient.mk I)))).map (e : _ →+* _) =
        (mulOppositeRingEquiv (A ⧸ I) (op f₁)).map eHom
      rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hG₁_op, hG₂b', hf₁_op]
    have hG₂b : G₂.map (Ideal.Quotient.mk I) = f₂ := by
      apply op_injective
      apply (mulOppositeRingEquiv (A ⧸ I)).injective
      apply Polynomial.map_injective eHom heHom_inj
      change (mulOppositeRingEquiv (A ⧸ I) (op (G₂.map (Ideal.Quotient.mk I)))).map (e : _ →+* _) =
        (mulOppositeRingEquiv (A ⧸ I) (op f₂)).map eHom
      rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hG₂_op, hG₁b', hf₂_op]
    obtain ⟨h1, h2⟩ := hR F hF f₁ f₂ hf₁ hf₂ hcop hbar F₁ F₂ G₁ G₂ hF₁ hF₂ hG₁ hG₂
      hF12 hG12 hF₁b hF₂b hG₁b hG₂b
    exact ⟨by rw [← hF₂_op, ← hG₂_op, h2], by rw [← hF₁_op, ← hG₁_op, h1]⟩
  · intro hL F hF f₁ f₂ hf₁ hf₂ hcop hbar F₁ F₂ G₁ G₂ hF₁ hF₂ hG₁ hG₂ hF12 hG12 hF₁b hF₂b hG₁b hG₂b
    let F' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op F)
    let F₁' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op F₂)
    let F₂' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op F₁)
    let G₁' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op G₂)
    let G₂' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op G₁)
    let f₁' : (Aᵐᵒᵖ ⧸ J)[X] := (mulOppositeRingEquiv (A ⧸ I) (op f₂)).map (e : _ →+* _)
    let f₂' : (Aᵐᵒᵖ ⧸ J)[X] := (mulOppositeRingEquiv (A ⧸ I) (op f₁)).map (e : _ →+* _)
    have hF' : F'.Monic := monic_mulOppositeRingEquiv_iff.mpr hF
    have hF₁' : F₁'.Monic := monic_mulOppositeRingEquiv_iff.mpr hF₂
    have hF₂' : F₂'.Monic := monic_mulOppositeRingEquiv_iff.mpr hF₁
    have hG₁' : G₁'.Monic := monic_mulOppositeRingEquiv_iff.mpr hG₂
    have hG₂' : G₂'.Monic := monic_mulOppositeRingEquiv_iff.mpr hG₁
    have hf₁' : f₁'.Monic := (monic_mulOppositeRingEquiv_iff.mpr hf₂).map _
    have hf₂' : f₂'.Monic := (monic_mulOppositeRingEquiv_iff.mpr hf₁).map _
    have hcop' : IsLeftCoprime f₁' f₂' :=
      ((isLeftCoprime_map_ringEquiv_iff e).mpr (isRightCoprime_iff_mulOpposite.mp hcop)).symm
    have hbar' : F'.map (Ideal.Quotient.mk J) = f₁' * f₂' := by
      dsimp [F', f₁', f₂']
      rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hbar, op_mul, map_mul,
        Polynomial.map_mul]
    have hF12' : F' = F₁' * F₂' := by
      dsimp [F', F₁', F₂']
      rw [hF12, op_mul, map_mul]
    have hG12' : F' = G₁' * G₂' := by
      dsimp [F', G₁', G₂']
      rw [hG12, op_mul, map_mul]
    have hF₁b' : F₁'.map (Ideal.Quotient.mk J) = f₁' := by
      dsimp [F₁', f₁']
      rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF₂b]
    have hF₂b' : F₂'.map (Ideal.Quotient.mk J) = f₂' := by
      dsimp [F₂', f₂']
      rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF₁b]
    have hG₁b' : G₁'.map (Ideal.Quotient.mk J) = f₁' := by
      dsimp [G₁', f₁']
      rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hG₂b]
    have hG₂b' : G₂'.map (Ideal.Quotient.mk J) = f₂' := by
      dsimp [G₂', f₂']
      rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hG₁b]
    obtain ⟨h1', h2'⟩ := hL F' hF' f₁' f₂' hf₁' hf₂' hcop' hbar' F₁' F₂' G₁' G₂' hF₁' hF₂' hG₁' hG₂'
      hF12' hG12' hF₁b' hF₂b' hG₁b' hG₂b'
    exact ⟨op_injective ((mulOppositeRingEquiv A).injective h2'),
      op_injective ((mulOppositeRingEquiv A).injective h1')⟩

/-- When multiplication in `A ⧸ I` is commutative, left Henselian and right Henselian coincide. -/
theorem isLeftHenselianPair_iff_isRightHenselianPair_of_commQuot {A : Type*} [Ring A]
    {I : Ideal A} [I.IsTwoSided] (hcomm : ∀ a b : A ⧸ I, a * b = b * a) :
    IsLeftHenselianPair A I ↔ IsRightHenselianPair A I := by
  simp only [IsLeftHenselianPair, IsRightHenselianPair,
    isLeftCoprime_iff_isRightCoprime_of_mul_comm hcomm]

/-- Existence of lifted monic factorizations in a quotient `(A ⧸ K, I ⧸ K)` (`K ≤ I`) when
`(A, I)` is left Henselian. -/
theorem IsLeftHenselianPair.exists_factorization_quotient {A : Type*} [Ring A] {I K : Ideal A}
    [I.IsTwoSided] [K.IsTwoSided] (hKI : K ≤ I) (hA : IsLeftHenselianPair A I) :
    have : (I.map (Ideal.Quotient.mk K)).IsTwoSided :=
      { mul_mem_of_left := fun {z y} hz ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨a, ha, rfl⟩ :=
            (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
          rw [← map_mul]
          exact Ideal.mem_map_of_mem _ (I.mul_mem_right r ha) }
    IsJacobsonPair (A ⧸ K) (I.map (Ideal.Quotient.mk K)) ∧
      ∀ (f : (A ⧸ K)[X]), f.Monic →
        ∀ (g₁ g₂ : ((A ⧸ K) ⧸ I.map (Ideal.Quotient.mk K))[X]),
          g₁.Monic → g₂.Monic → IsLeftCoprime g₁ g₂ →
            f.map (Ideal.Quotient.mk (I.map (Ideal.Quotient.mk K))) = g₁ * g₂ →
        ∃ (G₁ G₂ : (A ⧸ K)[X]),
          G₁.Monic ∧ G₂.Monic ∧ f = G₁ * G₂ ∧
            G₁.map (Ideal.Quotient.mk (I.map (Ideal.Quotient.mk K))) = g₁ ∧
            G₂.map (Ideal.Quotient.mk (I.map (Ideal.Quotient.mk K))) = g₂ := by
  have : (I.map (Ideal.Quotient.mk K)).IsTwoSided :=
    { mul_mem_of_left := fun {z y} hz ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, ha, rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
        rw [← map_mul]
        exact Ideal.mem_map_of_mem _ (I.mul_mem_right r ha) }
  let I' : Ideal (A ⧸ K) := I.map (Ideal.Quotient.mk K)
  let qK : A →+* A ⧸ K := Ideal.Quotient.mk K
  let qI : A →+* A ⧸ I := Ideal.Quotient.mk I
  let qI' : A ⧸ K →+* (A ⧸ K) ⧸ I' := Ideal.Quotient.mk I'
  let fwd : A ⧸ I →+* (A ⧸ K) ⧸ I' :=
    Ideal.Quotient.lift I (qI'.comp qK) fun a ha ↦
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem qK ha)
  let liftK : A ⧸ K →+* A ⧸ I :=
    Ideal.Quotient.lift K qI fun a ha ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (hKI ha)
  let bwd : (A ⧸ K) ⧸ I' →+* A ⧸ I :=
    Ideal.Quotient.lift I' liftK fun z hz ↦ by
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective qK Ideal.Quotient.mk_surjective).mp hz
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr ha
  let e : A ⧸ I ≃+* (A ⧸ K) ⧸ I' :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      right_inv := fun z ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        rfl
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }
  let eHom : A ⧸ I →+* (A ⧸ K) ⧸ I' := e.toRingHom
  have heHom_inj : Function.Injective eHom := e.injective
  have heq : qI'.comp qK = eHom.comp qI := by
    ext a
    rfl
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective qK Ideal.Quotient.mk_surjective).mp hz
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hu : IsUnit (1 + r * a) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hA.1 ha) r
    simpa using hu.map qK
  · intro f hf g₁ g₂ hg₁ hg₂ hcop hbar
    obtain ⟨F, hF, _, rfl⟩ := exists_monic_map_eq_of_surjective Ideal.Quotient.mk_surjective hf
    let f₁ : (A ⧸ I)[X] := g₁.map (e.symm : _ →+* _)
    let f₂ : (A ⧸ I)[X] := g₂.map (e.symm : _ →+* _)
    have hf₁ : f₁.Monic := hg₁.map _
    have hf₂ : f₂.Monic := hg₂.map _
    have hcop' : IsLeftCoprime f₁ f₂ :=
      (isLeftCoprime_map_ringEquiv_iff e).mp (by simpa [f₁, f₂, Polynomial.map_map] using hcop)
    have hbar' : F.map qI = f₁ * f₂ := by
      apply Polynomial.map_injective eHom heHom_inj
      have h1 : (F.map qI).map eHom = (F.map qK).map qI' := by
        rw [Polynomial.map_map, ← heq, ← Polynomial.map_map]
      rw [h1, hbar, Polynomial.map_mul]
      simp [f₁, f₂, eHom, Polynomial.map_map]
    obtain ⟨⟨F₁, F₂⟩, ⟨hF₁, hF₂, hF12, hF₁b, hF₂b⟩, _⟩ :=
      hA.2 F hF f₁ f₂ hf₁ hf₂ hcop' hbar'
    refine ⟨F₁.map qK, F₂.map qK, hF₁.map _, hF₂.map _, ?_, ?_, ?_⟩
    · rw [← Polynomial.map_mul, ← hF12]
    · rw [Polynomial.map_map, heq, ← Polynomial.map_map, hF₁b]
      simp [f₁, eHom, Polynomial.map_map]
    · rw [Polynomial.map_map, heq, ← Polynomial.map_map, hF₂b]
      simp [f₂, eHom, Polynomial.map_map]

end HenselianDefs

/-! ### 3. Uniqueness of lifting for perfect Jacobson pairs (Subsection 3.2, Proposition 3.1) -/

section Proposition31

private lemma mul_right_cancel_of_monic {R : Type*} [Ring R] {P Q M : R[X]}
    (hM : M.Monic) (h : P * M = Q * M) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hzero : (P - Q) * M = 0 := by rw [sub_mul, h, sub_self]
  have hlc : ((P - Q) * M).leadingCoeff = (P - Q).leadingCoeff := by
    rw [leadingCoeff_mul_monic hM]
  rw [hzero, leadingCoeff_zero] at hlc
  exact leadingCoeff_ne_zero.mpr hsub hlc.symm

private lemma eq_of_eq_mul_of_monic_of_natDegree_eq {R : Type*} [Ring R] [Nontrivial R]
    {F₂ G₂ K : R[X]} (hF₂ : F₂.Monic) (hG₂ : G₂.Monic)
    (hdeg : F₂.natDegree = G₂.natDegree) (hmul : F₂ = K * G₂) :
    F₂ = G₂ := by
  have hK0 : K ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hmul
    exact hF₂.ne_zero hmul
  have hnat : F₂.natDegree = K.natDegree + G₂.natDegree := by
    rw [hmul, natDegree_mul'
      (by rw [hG₂.leadingCoeff, mul_one]; exact leadingCoeff_ne_zero.mpr hK0)]
  have hKdeg : K.natDegree = 0 := by omega
  have hKC : K = C (K.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hKdeg
  have hlc : F₂.coeff G₂.natDegree = K.coeff 0 := by
    rw [hmul, hKC, coeff_C_mul, hG₂.coeff_natDegree, mul_one, coeff_C_zero]
  rw [← hdeg, hF₂.coeff_natDegree] at hlc
  rw [hmul, hKC, ← hlc, map_one, one_mul]

/-- **Proposition 3.1 (`\label{uniquenesslifting}`, left UFP)**: every perfect Jacobson pair is a
left unique factorization pair. -/
theorem IsPerfectPair.isLeftUFP_of_isJacobsonPair {A : Type*} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (hperf : IsPerfectPair A I) (hjac : IsJacobsonPair A I) :
    IsLeftUFP A I := by
  classical
  intro F hF f₁ f₂ hf₁ hf₂ hcop hbar F₁ F₂ G₁ G₂ hF₁ hF₂ hG₁ hG₂ hF12 hG12 hF₁b hF₂b hG₁b hG₂b
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hI_top : I ≠ ⊤ := fun htop ↦ (Ring.jacobson_lt_top A).ne (top_le_iff.mp (htop ▸ hjac))
    have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_top
    suffices h2 : F₂ = G₂ from ⟨mul_right_cancel_of_monic hF₂ (hF12.symm.trans (h2 ▸ hG12)), h2⟩
    by_contra hne
    let N : A[X] := F₂ - G₂
    have hN0 : N ≠ 0 := sub_ne_zero.mpr hne
    have hNI : MemCoeffs (I : Set A) N := by
      rw [← map_quotient_mk_eq_zero_iff]
      simp [N, hF₂b, hG₂b]
    have hex_m : ∃ m : ℕ, ¬ MemCoeffs (commutatorIdeal A I m : Set A) N := by
      by_contra hall
      push Not at hall
      apply hN0
      ext k
      have hk : N.coeff k ∈ ⨅ m : ℕ, commutatorIdeal A I m :=
        Ideal.mem_iInf.mpr fun m ↦ hall m k
      rw [isPerfectPair_def] at hperf
      rw [hperf, Ideal.mem_bot] at hk
      exact hk
    let m₀ := Nat.find hex_m
    have hm₀ : ¬ MemCoeffs (commutatorIdeal A I m₀ : Set A) N := Nat.find_spec hex_m
    cases hm₀_eq : m₀ with
    | zero =>
      rw [hm₀_eq, commutatorIdeal_zero] at hm₀
      exact hm₀ hNI
    | succ d =>
      have hd : MemCoeffs (commutatorIdeal A I d : Set A) N :=
        not_not.mp (Nat.find_min hex_m (by omega : d < m₀))
      have hd1 : ¬ MemCoeffs (commutatorIdeal A I (d + 1) : Set A) N := hm₀_eq ▸ hm₀
      have hcopA : IsLeftCoprime F₁ G₂ :=
        (isLeftCoprime_iff_map_quotient hjac hF₁ hG₂).mpr (by simpa [hF₁b, hG₂b] using hcop)
      obtain ⟨H₁, H₂, hH⟩ := isLeftCoprime_iff_exists.mp hcopA
      let K : A[X] := H₁ * G₁ + H₂ * F₂
      let J : Ideal A := commutatorIdeal A I (d + 1)
      have hF₂_eq : F₂ = K * G₂ + H₂ * (G₂ * N - N * G₂) := by
        have hF₂_sub : F₂ = G₂ + N := (add_sub_cancel G₂ F₂).symm
        have hstep1 : H₁ * (F₁ * F₂) = H₁ * (G₁ * G₂) := by rw [← hF12, hG12]
        have hstep2 : H₂ * (G₂ * F₂) = H₂ * (G₂ * (G₂ + N)) := by
          conv_lhs => rw [hF₂_sub]
        have hcomm_id : G₂ * (G₂ + N) = (G₂ + N) * G₂ + (G₂ * N - N * G₂) := by
          rw [mul_add, add_mul]
          abel
        calc
          F₂ = 1 * F₂ := (one_mul F₂).symm
          _ = (H₁ * F₁ + H₂ * G₂) * F₂ := by rw [← hH]
          _ = H₁ * (F₁ * F₂) + H₂ * (G₂ * F₂) := by rw [add_mul, mul_assoc, mul_assoc]
          _ = H₁ * (G₁ * G₂) + H₂ * (G₂ * (G₂ + N)) := by rw [hstep1, hstep2]
          _ = (H₁ * G₁) * G₂ + H₂ * ((G₂ + N) * G₂ + (G₂ * N - N * G₂)) := by
                rw [mul_assoc H₁ G₁ G₂, hcomm_id]
          _ = K * G₂ + H₂ * (G₂ * N - N * G₂) := by
                dsimp [K]
                rw [← hF₂_sub, add_mul, mul_add, mul_assoc H₂ F₂ G₂, add_assoc]
      have hcommJ : MemCoeffs (J : Set A) (G₂ * N - N * G₂) :=
        memCoeffs_commutator_of_memCoeffs
          (fun a x hx ↦ commutator_mem_commutatorStep a hx) G₂ hd
      have hremJ : MemCoeffs (J : Set A) (H₂ * (G₂ * N - N * G₂)) :=
        hcommJ.mul_left J H₂
      have hJtop : J ≠ ⊤ := fun htop ↦ hd1 fun k ↦ by
        dsimp only [J] at htop
        rw [htop]
        exact Submodule.mem_top
      have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJtop
      let qJ := Ideal.Quotient.mk J
      have hbarJ : F₂.map qJ = (K.map qJ) * (G₂.map qJ) := by
        have hrem0 : (H₂ * (G₂ * N - N * G₂)).map qJ = 0 :=
          map_quotient_mk_eq_zero_iff.mpr hremJ
        calc
          F₂.map qJ = (K * G₂ + H₂ * (G₂ * N - N * G₂)).map qJ := congr_arg _ hF₂_eq
          _ = (K.map qJ) * (G₂.map qJ) + 0 := by rw [Polynomial.map_add, Polynomial.map_mul, hrem0]
          _ = (K.map qJ) * (G₂.map qJ) := add_zero _
      have hdeg2 : (F₂.map qJ).natDegree = (G₂.map qJ).natDegree := by
        rw [hF₂.natDegree_map, hG₂.natDegree_map]
        have h1 : (F₂.map (Ideal.Quotient.mk I)).natDegree = F₂.natDegree := hF₂.natDegree_map _
        have h2 : (G₂.map (Ideal.Quotient.mk I)).natDegree = G₂.natDegree := hG₂.natDegree_map _
        rw [← h1, ← h2, hF₂b, hG₂b]
      have heqJ : F₂.map qJ = G₂.map qJ :=
        eq_of_eq_mul_of_monic_of_natDegree_eq (hF₂.map qJ) (hG₂.map qJ) hdeg2 hbarJ
      exact hd1 (map_quotient_mk_eq_iff.mp heqJ)

private lemma commutatorIdeal_mulOpposite_le (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    ∀ n : ℕ,
      commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal n ≤
        (commutatorIdeal A I n).toTwoSided.op.asIdeal
  | 0 => le_rfl
  | n + 1 => by
    refine commutatorStep_le_of_forall_comm fun a y hy ↦ ?_
    have hy' : unop y ∈ commutatorIdeal A I n :=
      by simpa using commutatorIdeal_mulOpposite_le A I n hy
    have hcomm : unop a * unop y - unop y * unop a ∈ commutatorIdeal A I (n + 1) :=
      commutator_mem_commutatorStep (unop a) hy'
    have hneg : unop (a * y - y * a) ∈ commutatorIdeal A I (n + 1) := by
      have heq : unop (a * y - y * a) = -(unop a * unop y - unop y * unop a) := by
        rw [unop_sub, unop_mul, unop_mul, neg_sub]
      rw [heq]
      exact (commutatorIdeal A I (n + 1)).neg_mem hcomm
    simpa using hneg

/-- **Proposition 3.1 (`\label{uniquenesslifting}`, right UFP)**: every perfect Jacobson pair is a
right unique factorization pair. -/
theorem IsPerfectPair.isRightUFP_of_isJacobsonPair {A : Type*} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (hperf : IsPerfectPair A I) (hjac : IsJacobsonPair A I) :
    IsRightUFP A I := by
  rw [isRightUFP_iff_mulOpposite]
  let J : Ideal Aᵐᵒᵖ := I.toTwoSided.op.asIdeal
  have hjac' : IsJacobsonPair Aᵐᵒᵖ J := fun x hx ↦
    (TauCeti.Ring.mem_jacobson_mulOpposite_iff (X := x)).mpr (hjac (by simpa [J] using hx))
  have hperf' : IsPerfectPair Aᵐᵒᵖ J := by
    rw [isPerfectPair_def, eq_bot_iff]
    intro x hx
    have hmem : unop x ∈ ⨅ n : ℕ, commutatorIdeal A I n := by
      refine Ideal.mem_iInf.mpr fun n ↦ ?_
      have hn : x ∈ (commutatorIdeal A I n).toTwoSided.op.asIdeal :=
        commutatorIdeal_mulOpposite_le A I n (Ideal.mem_iInf.mp hx n)
      simpa using hn
    rw [isPerfectPair_def] at hperf
    rw [hperf, Ideal.mem_bot] at hmem
    exact unop_injective hmem
  exact IsPerfectPair.isLeftUFP_of_isJacobsonPair hperf' hjac'

/-- **Proposition 3.1 (`\label{uniquenesslifting}`)**: every perfect Jacobson pair is a unique
factorization pair. -/
theorem IsPerfectPair.isUFP_of_isJacobsonPair {A : Type*} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (hperf : IsPerfectPair A I) (hjac : IsJacobsonPair A I) :
    IsUFP A I :=
  ⟨hperf.isLeftUFP_of_isJacobsonPair hjac, hperf.isRightUFP_of_isJacobsonPair hjac⟩

end Proposition31

end Papers.arxiv_2101_08098
