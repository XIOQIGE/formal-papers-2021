module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02135.VRRank

import Mathlib.Data.ZMod.Basic

/-!
# Cyclic Shift $O$ and Generalized $V_{R_g,k}$ Families (`arXiv:2103.02135`)

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of Section 5
(Remarks 5.2 and 5.3) of Robert X. J. Hao, *Combinatorial proofs of the Ramanujan type congruences
modulo 3*, Discrete Mathematics (2022), `arXiv:2103.02135`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2103_02135.cyclicShift`,
  `Papers.arxiv_2103_02135.cyclicShift_injective`,
  `Papers.arxiv_2103_02135.cyclicShiftEquiv`,
  `Papers.arxiv_2103_02135.cyclicShift_cube`,
  `Papers.arxiv_2103_02135.cyclicShift_eq_self_iff`,
  `Papers.arxiv_2103_02135.cyclicShift_ne_self`,
  `Papers.arxiv_2103_02135.remark_cyclicShift_orbits`:
  the head cyclic-shift map $O$, characterization of its fixed points, and its $3$-element orbit
  `Finpartition`.
- `Papers.arxiv_2103_02135.VGenElement`, `Papers.arxiv_2103_02135.VGenElementSigma`,
  `Papers.arxiv_2103_02135.vgenElementEquivSigma`,
  `Papers.arxiv_2103_02135.VGenElement.toVElement`,
  `Papers.arxiv_2103_02135.vrRankOfVGenElement`,
  `Papers.arxiv_2103_02135.vrRankGen`,
  `Papers.arxiv_2103_02135.oHatGen`,
  `Papers.arxiv_2103_02135.oHatGen_cube`,
  `Papers.arxiv_2103_02135.oHatGen_ne_self`,
  `Papers.arxiv_2103_02135.vrRankOfVGenElement_oHatGen_distinct`,
  `Papers.arxiv_2103_02135.remark_general_hlw_zz`,
  `Papers.arxiv_2103_02135.vgen_nonvacuous_witness`:
  generalized $V_{R_g,k}$ spaces closed under $\widehat{O}$, their $3$-element orbit
  `Finpartition` and mod-`3` divisibility, and a non-vacuous odd-head / staircase-tail witness.

## Source correspondence

Corresponds to `main.tex`:
- Section 5, Remark 5.2 (lines 841–850): `cyclicShift`, `cyclicShift_injective`,
  `cyclicShift_eq_self_iff`, `remark_cyclicShift_orbits`.
- Section 5, Remark 5.3 (``, lines 851–868): `VGenElement`, `oHatGen`,
  `remark_general_hlw_zz`, `vgen_nonvacuous_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Head Cyclic Shift $O$ -/

/-- The cyclic shift map $O$ on $V_{t,k}^n$ sending
$(\lambda^{(1)}, \lambda^{(2)}, \lambda^{(3)}, \lambda^{(4)}, \dots, \lambda^{(k)})$ to
$(\lambda^{(3)}, \lambda^{(1)}, \lambda^{(2)}, \lambda^{(4)}, \dots, \lambda^{(k)})$. -/
def cyclicShift {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : VElement t m Tail n where
  headWeights i := v.headWeights (i - 1)
  tailWeights := v.tailWeights
  sum_weights := by
    have hsum : ∑ i : Fin 3, v.headWeights (i - 1) = ∑ i : Fin 3, v.headWeights i := by
      simp only [Fin.sum_univ_three]
      have h0 : (0 : Fin 3) - 1 = 2 := rfl
      have h1 : (1 : Fin 3) - 1 = 0 := rfl
      have h2 : (2 : Fin 3) - 1 = 1 := rfl
      rw [h0, h1, h2]
      omega
    rw [hsum, v.sum_weights]
  head i := v.head (i - 1)
  tail := v.tail

/-- Head weights of `cyclicShift v`. -/
@[simp, grind =]
theorem cyclicShift_headWeights {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) (i : Fin 3) :
    (cyclicShift v).headWeights i = v.headWeights (i - 1) := by
  rfl

/-- Head part multisets of `cyclicShift v`. -/
@[simp, grind =]
theorem cyclicShift_head_parts {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) (i : Fin 3) :
    ((cyclicShift v).head i).1.parts = (v.head (i - 1)).1.parts := by
  rfl

/-- `cyclicShift` preserves `tailWeights`. -/
@[simp, grind =]
theorem cyclicShift_tailWeights {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : (cyclicShift v).tailWeights = v.tailWeights := by
  rfl

/-- `cyclicShift` leaves the tail components heterogeneously equal to those of `v`. -/
theorem cyclicShift_tail {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : HEq (cyclicShift v).tail v.tail := by
  exact HEq.rfl

/-- `cyclicShift` preserves the sum of the three head weights. -/
theorem cyclicShift_sum_headWeights {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) :
    ∑ i : Fin 3, (cyclicShift v).headWeights i = ∑ i : Fin 3, v.headWeights i := by
  have h1 := (cyclicShift v).sum_weights
  have h2 := v.sum_weights
  rw [cyclicShift_tailWeights] at h1
  omega

/-- Iterating `cyclicShift` three times returns every element of $V_{t,k}^n$ to itself. -/
@[simp, grind =]
theorem cyclicShift_cube {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : cyclicShift (cyclicShift (cyclicShift v)) = v := by
  refine VElement.eq_of_head_parts_eq (fun i ↦ ?_) rfl HEq.rfl
  simp only [cyclicShift_head_parts]
  have hi : i - 1 - 1 - 1 = i := by
    rcases i with ⟨_ | _ | _ | k, hk⟩ <;> [rfl; rfl; rfl; omega]
  rw [hi]

/-- `cyclicShift` packaged as an equivalence `VElement t m Tail n ≃ VElement t m Tail n`. -/
def cyclicShiftEquiv {t m n : ℕ} {Tail : Fin m → ℕ → Type*} :
    VElement t m Tail n ≃ VElement t m Tail n where
  toFun := cyclicShift
  invFun v := cyclicShift (cyclicShift v)
  left_inv v := cyclicShift_cube v
  right_inv v := cyclicShift_cube v

/-- Evaluation of `cyclicShiftEquiv` on `v`. -/
@[simp, grind =]
theorem cyclicShiftEquiv_apply {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : cyclicShiftEquiv v = cyclicShift v := by
  rfl

/-- Evaluation of `cyclicShiftEquiv.symm` on `v`. -/
@[simp, grind =]
theorem cyclicShiftEquiv_symm_apply {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : cyclicShiftEquiv.symm v = cyclicShift (cyclicShift v) := by
  rfl

/-- `cyclicShift` is injective on `VElement t m Tail n`. -/
theorem cyclicShift_injective {t m n : ℕ} {Tail : Fin m → ℕ → Type*} :
    Function.Injective (cyclicShift (t := t) (m := m) (Tail := Tail) (n := n)) :=
  cyclicShiftEquiv.injective

/-- The fixed-point set of `cyclicShift` consists precisely of those elements whose three head
partitions are equal. -/
theorem cyclicShift_eq_self_iff {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) :
    cyclicShift v = v ↔
      (v.head 0).1.parts = (v.head 1).1.parts ∧ (v.head 1).1.parts = (v.head 2).1.parts := by
  constructor
  · intro heq
    have h1 : ((cyclicShift v).head 1).1.parts = (v.head 1).1.parts := by rw [heq]
    have h2 : ((cyclicShift v).head 2).1.parts = (v.head 2).1.parts := by rw [heq]
    rw [cyclicShift_head_parts] at h1 h2
    have h10 : (1 : Fin 3) - 1 = 0 := rfl
    have h21 : (2 : Fin 3) - 1 = 1 := rfl
    rw [h10] at h1
    rw [h21] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h01, h12⟩
    refine VElement.eq_of_head_parts_eq (fun i ↦ ?_) rfl HEq.rfl
    rw [cyclicShift_head_parts]
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h
    · obtain rfl : i = 0 := Fin.ext h
      exact (h01.trans h12).symm
    · obtain rfl : i = 1 := Fin.ext h
      exact h01
    · obtain rfl : i = 2 := Fin.ext h
      exact h12

/-- When the sum of the three head weights of `v` is not divisible by `3`, `cyclicShift v ≠ v`. -/
theorem cyclicShift_ne_self {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    {v : VElement t m Tail n} (hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0) :
    cyclicShift v ≠ v := by
  intro heq
  obtain ⟨h01, h12⟩ := (cyclicShift_eq_self_iff v).mp heq
  have hw01 : v.headWeights 0 = v.headWeights 1 := by
    rw [← (v.head 0).1.parts_sum, ← (v.head 1).1.parts_sum, h01]
  have hw12 : v.headWeights 1 = v.headWeights 2 := by
    rw [← (v.head 1).1.parts_sum, ← (v.head 2).1.parts_sum, h12]
  have h3 : ∑ i : Fin 3, v.headWeights i = 3 * v.headWeights 0 := by
    rw [Fin.sum_univ_three, ← hw12, ← hw01]
    omega
  rw [h3] at hsum
  exact hsum (Nat.mul_mod_right 3 _)

/-- Under the tail weight obstruction, the cyclic shift map `O` partitions `R (3 * n + j)` into
`3`-element orbits. -/
theorem remark_cyclicShift_orbits {R : ℕ → Type*} {t m n j : ℕ} {Tail : Fin m → ℕ → Type*}
    [Fintype (R (3 * n + j))] [DecidableEq (R (3 * n + j))]
    (Λ : R (3 * n + j) ≃ VElement t m Tail (3 * n + j))
    (h_tail : ∀ (N : ℕ) (v : VElement t m Tail N),
      (∑ i : Fin m, v.tailWeights i) % 3 ≠ j % 3) :
    ∃ P : Finpartition (Finset.univ : Finset (R (3 * n + j))),
      ∃ T : R (3 * n + j) ≃ R (3 * n + j),
        (∀ x, T (T (T x)) = x) ∧
        ∀ O ∈ P.parts, O.card = 3 ∧ ∀ x ∈ O, O = {x, T x, T (T x)} := by
  let T : R (3 * n + j) ≃ R (3 * n + j) := Λ.trans (cyclicShiftEquiv.trans Λ.symm)
  have h3 (x : R (3 * n + j)) : T (T (T x)) = x := by
    simp [T, cyclicShift_cube]
  have hne (x : R (3 * n + j)) : T x ≠ x := by
    intro h
    have hsum : (∑ i : Fin 3, (Λ x).headWeights i) % 3 ≠ 0 :=
      sum_headWeights_mod_three_ne_zero_of_tail (Λ x) (h_tail (3 * n + j) (Λ x))
    dsimp [T] at h
    exact cyclicShift_ne_self hsum (Λ.symm.injective (by simpa using h))
  refine ⟨orbitFinpartition T h3, T, h3, fun O hO ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_parts_orbitFinpartition.mp hO
  exact ⟨orbit_card_eq_three h3 hne a, fun x hx ↦ orbit_eq_of_mem h3 hx⟩

/-! ### Generalized $V_{R_g,k}$ Families -/

/-- Generalized $V_{R_g,k}^n$ elements ($k = m + 3$): three head partitions satisfying an arbitrary
restriction predicate `P`, together with `m` tail components, whose weights sum to `n`. -/
@[ext]
structure VGenElement (P : ∀ {w : ℕ}, Nat.Partition w → Prop) (m : ℕ)
    (Tail : Fin m → ℕ → Type*) (n : ℕ) where
  /-- Weights of the three head partitions. -/
  headWeights : Fin 3 → ℕ
  /-- Weights of the `m` tail components. -/
  tailWeights : Fin m → ℕ
  /-- Total weight constraint equating the sum of all component weights to `n`. -/
  sum_weights : (∑ i : Fin 3, headWeights i) + (∑ i : Fin m, tailWeights i) = n
  /-- The three head partitions satisfying `P`. -/
  head : ∀ i : Fin 3, { p : Nat.Partition (headWeights i) // P p }
  /-- The `m` tail components. -/
  tail : ∀ i : Fin m, Tail i (tailWeights i)

/-- Bounded-weight sigma representation of `VGenElement P m Tail n`. -/
abbrev VGenElementSigma (P : ∀ {w : ℕ}, Nat.Partition w → Prop) (m : ℕ)
    (Tail : Fin m → ℕ → Type*) (n : ℕ) :=
  Σ w : { w : (Fin 3 → Fin (n + 1)) × (Fin m → Fin (n + 1)) //
      (∑ i : Fin 3, (w.1 i : ℕ)) + (∑ i : Fin m, (w.2 i : ℕ)) = n },
    (∀ i : Fin 3, { p : Nat.Partition (w.1.1 i : ℕ) // P p }) ×
      (∀ i : Fin m, Tail i (w.1.2 i : ℕ))

/-- Equivalence between `VGenElement P m Tail n` and its bounded-weight sigma representation. -/
def vgenElementEquivSigma {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} :
    VGenElement P m Tail n ≃ VGenElementSigma P m Tail n where
  toFun v :=
    ⟨⟨(fun i ↦ ⟨v.headWeights i, by
          have h1 : v.headWeights i ≤ ∑ j : Fin 3, v.headWeights j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have h2 := v.sum_weights
          omega⟩,
        fun i ↦ ⟨v.tailWeights i, by
          have h1 : v.tailWeights i ≤ ∑ j : Fin m, v.tailWeights j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have h2 := v.sum_weights
          omega⟩),
      v.sum_weights⟩,
     (v.head, v.tail)⟩
  invFun s :=
    { headWeights := fun i ↦ (s.1.1.1 i : ℕ)
      tailWeights := fun i ↦ (s.1.1.2 i : ℕ)
      sum_weights := s.1.2
      head := s.2.1
      tail := s.2.2 }
  left_inv v := by cases v; rfl
  right_inv s := by rcases s with ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩; rfl

/-- Decidable equality on `VGenElement` when each tail fiber has decidable equality. -/
instance instDecidableEqVGenElement {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} [∀ i w, DecidableEq (Tail i w)] :
    DecidableEq (VGenElement P m Tail n) :=
  Equiv.decidableEq vgenElementEquivSigma

/-- Finiteness of `VGenElement` when each tail fiber is finite and `P` is decidable. -/
instance instFintypeVGenElement {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} [∀ i w, Fintype (Tail i w)]
    [∀ w (p : Nat.Partition w), Decidable (P p)] :
    Fintype (VGenElement P m Tail n) :=
  Fintype.ofEquiv (VGenElementSigma P m Tail n) vgenElementEquivSigma.symm

/-- Canonical inclusion of `VGenElement P m Tail n` into `VElement 1 m Tail n`. -/
def VGenElement.toVElement {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (v : VGenElement P m Tail n) : VElement 1 m Tail n where
  headWeights := v.headWeights
  tailWeights := v.tailWeights
  sum_weights := v.sum_weights
  head i := ⟨(v.head i).1, fun a _ ↦ one_dvd a⟩
  tail := v.tail

/-- Head weights of `v.toVElement`. -/
@[simp, grind =]
theorem VGenElement.toVElement_headWeights {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (v : VGenElement P m Tail n) :
    v.toVElement.headWeights = v.headWeights := by
  rfl

/-- Tail weights of `v.toVElement`. -/
@[simp, grind =]
theorem VGenElement.toVElement_tailWeights {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (v : VGenElement P m Tail n) :
    v.toVElement.tailWeights = v.tailWeights := by
  rfl

/-- Head part multisets of `v.toVElement`. -/
@[simp, grind =]
theorem VGenElement.toVElement_head_parts {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (v : VGenElement P m Tail n) (i : Fin 3) :
    (v.toVElement.head i).1.parts = (v.head i).1.parts := by
  rfl

/-- `VGenElement.toVElement` is injective. -/
theorem VGenElement.toVElement_injective {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} :
    Function.Injective (VGenElement.toVElement (P := P) (m := m) (Tail := Tail) (n := n)) := by
  intro u v huv
  have hhw : u.headWeights = v.headWeights := congrArg VElement.headWeights huv
  have htw : u.tailWeights = v.tailWeights := congrArg VElement.tailWeights huv
  have hh : ∀ i : Fin 3, (u.head i).1.parts = (v.head i).1.parts := fun i ↦ by
    have hi := congrArg (fun e : VElement 1 m Tail n ↦ (e.head i).1.parts) huv
    simpa only [VGenElement.toVElement_head_parts] using hi
  have hteq : HEq u.tail v.tail := (VElement.ext_iff.mp huv).2.2.2
  cases u with | mk hw₁ tw₁ sw₁ h₁ t₁ =>
  cases v with | mk hw₂ tw₂ sw₂ h₂ t₂ =>
  dsimp only at hhw htw hh hteq
  subst hhw
  subst htw
  have ht : t₁ = t₂ := eq_of_heq hteq
  subst ht
  congr 1
  funext i
  exact Subtype.ext (Nat.Partition.ext (hh i))

/-- The $V_R$-rank of an element of $V_{R_g,k}$. -/
def vrRankOfVGenElement {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (v : VGenElement P m Tail n) : ℤ :=
  vrRankOfVElement v.toVElement

/-- Definitional unfolding of `vrRankOfVGenElement`. -/
theorem vrRankOfVGenElement_def {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (v : VGenElement P m Tail n) :
    vrRankOfVGenElement v = ((v.head 0).1.parts.card : ℤ) - ((v.head 1).1.parts.card : ℤ) := by
  rw [vrRankOfVGenElement, vrRankOfVElement_def, VGenElement.toVElement_head_parts,
    VGenElement.toVElement_head_parts]

/-- The $V_R$-rank of an element `x` under a bijection `Λ` onto `VGenElement P m Tail n`. -/
def vrRankGen {α : Type*} {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (Λ : α ≃ VGenElement P m Tail n) (x : α) : ℤ :=
  vrRankOfVGenElement (Λ x)

/-- Definitional unfolding of `vrRankGen`. -/
theorem vrRankGen_def {α : Type*} {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (Λ : α ≃ VGenElement P m Tail n) (x : α) :
    vrRankGen Λ x = vrRankOfVGenElement (Λ x) := by
  rfl

/-- Lift of $\widehat{O}$ to `VGenElement P m Tail n` when `P` is closed under `oHat` on elements
with head weight sum nonzero modulo `3`. -/
def oHatGen {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*}
    (h_closed : ∀ (v : VGenElement P m Tail n),
      (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 →
      ∀ i : Fin 3, P ((oHat v.toVElement).head i).1)
    (v : VGenElement P m Tail n) : VGenElement P m Tail n :=
  if hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 then
    { headWeights := (oHat v.toVElement).headWeights
      tailWeights := v.tailWeights
      sum_weights := by simpa [oHat_tailWeights] using (oHat v.toVElement).sum_weights
      head := fun i ↦ ⟨((oHat v.toVElement).head i).1, h_closed v hsum i⟩
      tail := v.tail }
  else v

/-- Definitional unfolding of `oHatGen`. -/
theorem oHatGen_def {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*}
    (h_closed : ∀ (v : VGenElement P m Tail n),
      (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 →
      ∀ i : Fin 3, P ((oHat v.toVElement).head i).1)
    (v : VGenElement P m Tail n) :
    oHatGen h_closed v =
      if hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 then
        { headWeights := (oHat v.toVElement).headWeights
          tailWeights := v.tailWeights
          sum_weights := by simpa [oHat_tailWeights] using (oHat v.toVElement).sum_weights
          head := fun i ↦ ⟨((oHat v.toVElement).head i).1, h_closed v hsum i⟩
          tail := v.tail }
      else v := by
  rfl

/-- When the sum of head weights is not divisible by `3`, `oHatGen` commutes with `toVElement`. -/
@[simp, grind =]
theorem oHatGen_toVElement {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*}
    (h_closed : ∀ (v : VGenElement P m Tail n),
      (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 →
      ∀ i : Fin 3, P ((oHat v.toVElement).head i).1)
    {v : VGenElement P m Tail n} (hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0) :
    (oHatGen h_closed v).toVElement = oHat v.toVElement := by
  dsimp only [oHatGen]
  split_ifs
  exact VElement.eq_of_head_parts_eq (fun _ ↦ rfl)
    (oHat_tailWeights v.toVElement).symm (oHat_tail v.toVElement).symm

/-- `oHatGen` preserves the sum of the three head weights. -/
@[simp, grind =]
theorem oHatGen_sum_headWeights {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*}
    (h_closed : ∀ (v : VGenElement P m Tail n),
      (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 →
      ∀ i : Fin 3, P ((oHat v.toVElement).head i).1)
    (v : VGenElement P m Tail n) :
    ∑ i : Fin 3, (oHatGen h_closed v).headWeights i = ∑ i : Fin 3, v.headWeights i := by
  by_cases hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0
  · calc ∑ i : Fin 3, (oHatGen h_closed v).headWeights i
        = ∑ i : Fin 3, (oHatGen h_closed v).toVElement.headWeights i := rfl
      _ = ∑ i : Fin 3, (oHat v.toVElement).headWeights i := by rw [oHatGen_toVElement h_closed hsum]
      _ = ∑ i : Fin 3, v.toVElement.headWeights i := oHat_sum_headWeights _
      _ = ∑ i : Fin 3, v.headWeights i := rfl
  · simp [oHatGen, hsum]

/-- Iterating `oHatGen` three times is the identity on `VGenElement P m Tail n`. -/
@[simp, grind =]
theorem oHatGen_cube {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*}
    (h_closed : ∀ (v : VGenElement P m Tail n),
      (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 →
      ∀ i : Fin 3, P ((oHat v.toVElement).head i).1)
    (v : VGenElement P m Tail n) :
    oHatGen h_closed (oHatGen h_closed (oHatGen h_closed v)) = v := by
  by_cases hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0
  · have hsum1 : (∑ i : Fin 3, (oHatGen h_closed v).headWeights i) % 3 ≠ 0 := by
      rwa [oHatGen_sum_headWeights]
    have hsum2 : (∑ i : Fin 3, (oHatGen h_closed (oHatGen h_closed v)).headWeights i) % 3 ≠ 0 := by
      rwa [oHatGen_sum_headWeights]
    apply VGenElement.toVElement_injective
    rw [oHatGen_toVElement h_closed hsum2, oHatGen_toVElement h_closed hsum1,
      oHatGen_toVElement h_closed hsum, oHat_cube]
  · simp [oHatGen, hsum]

/-- When the sum of the three head weights of `v : VGenElement P m Tail n` is not divisible by `3`,
`oHatGen h_closed v ≠ v`. -/
theorem oHatGen_ne_self {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*}
    (h_closed : ∀ (v : VGenElement P m Tail n),
      (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 →
      ∀ i : Fin 3, P ((oHat v.toVElement).head i).1)
    {v : VGenElement P m Tail n} (hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0) :
    oHatGen h_closed v ≠ v := by
  intro heq
  apply oHat_ne_self (v := v.toVElement) hsum
  rw [← oHatGen_toVElement h_closed hsum]
  exact congrArg VGenElement.toVElement heq

/-- When the sum of the three head weights of `v : VGenElement P m Tail n` is not divisible by `3`,
the $V_R$-ranks of `v`, `oHatGen h_closed v`, and `oHatGen h_closed (oHatGen h_closed v)` take
three pairwise distinct values modulo `3`. -/
theorem vrRankOfVGenElement_oHatGen_distinct {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n : ℕ}
    {Tail : Fin m → ℕ → Type*}
    (h_closed : ∀ (v : VGenElement P m Tail n),
      (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 →
      ∀ i : Fin 3, P ((oHat v.toVElement).head i).1)
    {v : VGenElement P m Tail n} (hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0) :
    (vrRankOfVGenElement v : ZMod 3) ≠ (vrRankOfVGenElement (oHatGen h_closed v) : ZMod 3) ∧
      (vrRankOfVGenElement (oHatGen h_closed v) : ZMod 3) ≠
        (vrRankOfVGenElement (oHatGen h_closed (oHatGen h_closed v)) : ZMod 3) ∧
      (vrRankOfVGenElement (oHatGen h_closed (oHatGen h_closed v)) : ZMod 3) ≠
        (vrRankOfVGenElement v : ZMod 3) := by
  have hsum1 : (∑ i : Fin 3, (oHatGen h_closed v).headWeights i) % 3 ≠ 0 := by
    rwa [oHatGen_sum_headWeights]
  simp only [vrRankOfVGenElement, oHatGen_toVElement h_closed hsum1,
    oHatGen_toVElement h_closed hsum]
  exact vrRankOfVElement_oHat_distinct (v := v.toVElement) hsum

/-- Generalized $V_R$-rank theorem for $V_{R_g,k}$: if `P` is closed under `oHat` (when the head
weight sum is nonzero modulo `3`) and tail weights avoid `j [MOD 3]`, then `R (3 * n + j)` admits
a `3`-element orbit `Finpartition` with distinct $V_R$-ranks modulo `3`, and `3` divides
`Fintype.card (R (3 * n + j))`. -/
theorem remark_general_hlw_zz {R : ℕ → Type*}
    {P : ∀ {w : ℕ}, Nat.Partition w → Prop} {m n j : ℕ}
    {Tail : Fin m → ℕ → Type*}
    [Fintype (R (3 * n + j))] [DecidableEq (R (3 * n + j))]
    (Λ : R (3 * n + j) ≃ VGenElement P m Tail (3 * n + j))
    (h_closed : ∀ (N : ℕ) (v : VGenElement P m Tail N),
      (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 →
      ∀ i : Fin 3, P ((oHat v.toVElement).head i).1)
    (h_tail : ∀ (N : ℕ) (v : VGenElement P m Tail N),
      (∑ i : Fin m, v.tailWeights i) % 3 ≠ j % 3) :
    (∃ Q : Finpartition (Finset.univ : Finset (R (3 * n + j))),
      ∃ T : R (3 * n + j) ≃ R (3 * n + j),
        (∀ x, T (T (T x)) = x) ∧
        Q.parts.card = Fintype.card (R (3 * n + j)) / 3 ∧
        ∀ O ∈ Q.parts, O.card = 3 ∧
          (O.image (fun x ↦ (vrRankGen Λ x : ZMod 3))).card = 3 ∧
          ∀ x ∈ O, O = {x, T x, T (T x)}) ∧
      3 ∣ Fintype.card (R (3 * n + j)) := by
  let hc := h_closed (3 * n + j)
  let oEquiv : VGenElement P m Tail (3 * n + j) ≃ VGenElement P m Tail (3 * n + j) :=
    { toFun := oHatGen hc
      invFun := fun v ↦ oHatGen hc (oHatGen hc v)
      left_inv := oHatGen_cube hc
      right_inv := oHatGen_cube hc }
  let T : R (3 * n + j) ≃ R (3 * n + j) := Λ.trans (oEquiv.trans Λ.symm)
  have h3 (x : R (3 * n + j)) : T (T (T x)) = x := by
    simp [T, oEquiv, oHatGen_cube]
  have hsum (x : R (3 * n + j)) : (∑ i : Fin 3, (Λ x).headWeights i) % 3 ≠ 0 := by
    have htw := h_tail (3 * n + j) (Λ x)
    have hsw := (Λ x).sum_weights
    omega
  have hne (x : R (3 * n + j)) : T x ≠ x := by
    intro h
    dsimp [T, oEquiv] at h
    exact oHatGen_ne_self hc (hsum x) (Λ.symm.injective (by simpa using h))
  have hdist (x : R (3 * n + j)) :
      (vrRankGen Λ x : ZMod 3) ≠ (vrRankGen Λ (T x) : ZMod 3) ∧
      (vrRankGen Λ (T x) : ZMod 3) ≠ (vrRankGen Λ (T (T x)) : ZMod 3) ∧
      (vrRankGen Λ (T (T x)) : ZMod 3) ≠ (vrRankGen Λ x : ZMod 3) := by
    simpa [vrRankGen_def, T, oEquiv] using vrRankOfVGenElement_oHatGen_distinct hc (hsum x)
  refine ⟨⟨orbitFinpartition T h3, T, h3, orbitFinpartition_parts_card T h3 hne, fun O hO ↦ ?_⟩,
    orbit_card_dvd_three T h3 hne⟩
  obtain ⟨a, rfl⟩ := mem_parts_orbitFinpartition.mp hO
  exact ⟨orbit_card_eq_three h3 hne a, orbit_image_card_eq_three hdist a,
    fun x hx ↦ orbit_eq_of_mem h3 hx⟩

/-- Non-vacuous intended-domain witness for `remark_general_hlw_zz`: restricting head partitions to
odd parts (`∀ a ∈ p.parts, Odd a`) with staircase tail `V14Tail` yields a nonempty family at size
`5` whose cardinality at `3 * n + 2` is divisible by `3` with a `3`-element orbit partition. -/
theorem vgen_nonvacuous_witness (n : ℕ) :
    (∃ Q : Finpartition (Finset.univ :
          Finset (VGenElement (fun {w} (p : Nat.Partition w) ↦ ∀ a ∈ p.parts, Odd a)
            1 V14Tail (3 * n + 2))),
        ∃ T : VGenElement (fun {w} (p : Nat.Partition w) ↦ ∀ a ∈ p.parts, Odd a)
              1 V14Tail (3 * n + 2) ≃
            VGenElement (fun {w} (p : Nat.Partition w) ↦ ∀ a ∈ p.parts, Odd a)
              1 V14Tail (3 * n + 2),
          (∀ x, T (T (T x)) = x) ∧
          Q.parts.card = Fintype.card
            (VGenElement (fun {w} (p : Nat.Partition w) ↦ ∀ a ∈ p.parts, Odd a)
              1 V14Tail (3 * n + 2)) / 3 ∧
          ∀ O ∈ Q.parts, O.card = 3 ∧
            (O.image (fun x ↦ (vrRankGen (Equiv.refl _) x : ZMod 3))).card = 3 ∧
            ∀ x ∈ O, O = {x, T x, T (T x)}) ∧
      3 ∣ Fintype.card
        (VGenElement (fun {w} (p : Nat.Partition w) ↦ ∀ a ∈ p.parts, Odd a)
          1 V14Tail (3 * n + 2)) ∧
      0 < Fintype.card
        (VGenElement (fun {w} (p : Nat.Partition w) ↦ ∀ a ∈ p.parts, Odd a)
          1 V14Tail 5) := by
  have h_closed : ∀ (N : ℕ)
      (v : VGenElement (fun {w} (p : Nat.Partition w) ↦ ∀ a ∈ p.parts, Odd a) 1 V14Tail N),
      (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 →
      ∀ i : Fin 3, ∀ a ∈ ((oHat v.toVElement).head i).1.parts, Odd a := by
    intro N v _ i a ha
    by_cases h1 : headModCount 1 v.toVElement % 3 ≠ 0
    · rw [oHat_head_parts_of_mod_one_ne_zero h1 i] at ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact (v.head i).2 a
          (by simpa [VGenElement.toVElement_head_parts] using Multiset.mem_of_mem_filter ha)
      · exact (v.head (i - 1)).2 a
          (by simpa [VGenElement.toVElement_head_parts] using Multiset.mem_of_mem_filter ha)
    · have h1' : headModCount 1 v.toVElement % 3 = 0 := not_not.mp h1
      by_cases h2 : headModCount 2 v.toVElement % 3 ≠ 0
      · rw [oHat_head_parts_of_mod_one_eq_zero h1' h2 i] at ha
        rcases Multiset.mem_add.mp ha with ha | ha
        · exact (v.head i).2 a
            (by simpa [VGenElement.toVElement_head_parts] using Multiset.mem_of_mem_filter ha)
        · exact (v.head (i - 1)).2 a
            (by simpa [VGenElement.toVElement_head_parts] using Multiset.mem_of_mem_filter ha)
      · rw [oHat_of_mod_eq_zero h1' (not_not.mp h2)] at ha
        exact (v.head i).2 a (by simpa [VGenElement.toVElement_head_parts] using ha)
  have h_tail : ∀ (N : ℕ)
      (v : VGenElement (fun {w} (p : Nat.Partition w) ↦ ∀ a ∈ p.parts, Odd a) 1 V14Tail N),
      (∑ i : Fin 1, v.tailWeights i) % 3 ≠ 2 % 3 := fun N v ↦ by
    simpa [VGenElement.toVElement_tailWeights] using
      staircase_sum_mod_three_ne_two N v.toVElement
  have hres := remark_general_hlw_zz (n := n) (j := 2) (Equiv.refl _) h_closed h_tail
  let w₀ : VGenElement (fun {w} (p : Nat.Partition w) ↦ ∀ a ∈ p.parts, Odd a) 1 V14Tail 5 :=
    { headWeights := ![3, 1, 0]
      tailWeights := ![1]
      sum_weights := by decide
      head
        | 0 =>
          ⟨{ parts := ([3] : Multiset ℕ)
             parts_pos := by decide
             parts_sum := by decide }, by decide⟩
        | 1 =>
          ⟨{ parts := ([1] : Multiset ℕ)
             parts_pos := by decide
             parts_sum := by decide }, by decide⟩
        | 2 =>
          ⟨{ parts := 0
             parts_pos := by decide
             parts_sum := by decide }, by decide⟩
      tail
        | 0 =>
          ⟨{ parts := ([1] : Multiset ℕ)
             parts_pos := by decide
             parts_sum := by decide },
           (isStaircase_iff _).mpr ⟨1, by decide⟩⟩ }
  exact ⟨hres.1, hres.2, Fintype.card_pos_iff.mpr ⟨w₀⟩⟩

end Papers.arxiv_2103_02135
