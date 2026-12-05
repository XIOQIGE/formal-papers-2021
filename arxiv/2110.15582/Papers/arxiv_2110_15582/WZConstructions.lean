module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Chase, Petr Lisonek, "Construction
   of APN permutations via Walsh zero spaces", arXiv:2110.15582 (v1),
   https://arxiv.org/abs/2110.15582. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15582.Defs
public import Papers.arxiv_2110_15582.GoldWalshZeros

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Ring

/-!
# Constructions of Walsh Zero Spaces for Gold APN Permutations

This module formalizes Section 4 of Benjamin Chase and Petr Lisoněk,
*Construction of APN permutations via Walsh zero spaces* (`arXiv:2110.15582v1`), working over any
finite field `F` of characteristic `2` with `[Algebra (ZMod 2) F]`:

* `compWZLeft`, `compWZSpace`, `finrank_compWZLeft_add_finrank`, `prop_comp`, `compWZSpace_bot`,
  `compWZSpace_top`: **Proposition 4.1**, constructing the product WZ space $X \times S$ from any
  $i$-compatible subspace $S \le F$ and recovering the trivial WZ spaces at $S = \bot, \top$.
* `xiWZMap`, `xiWZSpace`, `prop_xi`, `xiWZSpace_eq_trivialWZSpaceLeft_of_zero_or_one`:
  **Proposition 4.2** and its remark, constructing the $\mathbb{F}_{2^3}$-parametrized graph WZ
  spaces when $3 \mid [F : \mathbb{F}_2]$.
* `traceSubfieldWZSpace`, `prop_trace_subfield`: **Proposition 4.3**, constructing WZ spaces from
  relative traces $\mathrm{Tr}_m^n$ onto any subfield $\mathbb{F}_{2^m} \subseteq F$.
* `traceFullWZSpace`, `traceFullWZSpace_eq_traceSubfieldWZSpace`, `isWZSpace_traceFullWZSpace`:
  the $m = n$ specialization of Proposition 4.3.
-/

public section

namespace Papers.arxiv_2110_15582

/-! ### 1. Proposition 4.1: Product WZ Spaces from `i`-Compatible Subspaces -/

section PropComp

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The left factor
$X = \{x \in F : \forall s \in S,\, \mathrm{Tr}(s^{-1/(2^i+1)} x) = 0\}$
in Proposition 4.1. -/
noncomputable def compWZLeft (i : ℕ) (S : Submodule (ZMod 2) F) : Submodule (ZMod 2) F where
  carrier := {x : F | ∀ s ∈ S, Algebra.trace (ZMod 2) F (goldInvPow i s * x) = 0}
  add_mem' {x y} hx hy s hs := by
    rw [mul_add, map_add, hx s hs, hy s hs, add_zero]
  zero_mem' s _ := by
    rw [mul_zero, map_zero]
  smul_mem' c {x} hx s hs := by
    rw [mul_smul_comm, LinearMap.map_smul, hx s hs, smul_zero]

/-- Definitional carrier characterization of `compWZLeft`. -/
theorem compWZLeft_def (i : ℕ) (S : Submodule (ZMod 2) F) :
    (compWZLeft i S : Set F) =
      {x : F | ∀ s ∈ S, Algebra.trace (ZMod 2) F (goldInvPow i s * x) = 0} := by rfl

/-- Membership in `compWZLeft`. -/
@[simp]
theorem mem_compWZLeft {i : ℕ} {S : Submodule (ZMod 2) F} {x : F} :
    x ∈ compWZLeft i S ↔ ∀ s ∈ S, Algebra.trace (ZMod 2) F (goldInvPow i s * x) = 0 := by
  exact Iff.rfl

/-- The product WZ space $X \times S$ of Proposition 4.1. -/
noncomputable def compWZSpace (i : ℕ) (S : Submodule (ZMod 2) F) : Submodule (ZMod 2) (F × F) :=
  (compWZLeft i S).prod S

/-- Definitional unfolding of `compWZSpace`. -/
theorem compWZSpace_def (i : ℕ) (S : Submodule (ZMod 2) F) :
    compWZSpace i S = (compWZLeft i S).prod S := by rfl

/-- Membership in `compWZSpace`. -/
@[simp]
theorem mem_compWZSpace {i : ℕ} {S : Submodule (ZMod 2) F} {p : F × F} :
    p ∈ compWZSpace i S ↔ p.1 ∈ compWZLeft i S ∧ p.2 ∈ S := by
  rw [compWZSpace_def, Submodule.mem_prod]

variable [Finite F]

private noncomputable def traceDualEquiv :
    F ≃ₗ[ZMod 2] Module.Dual (ZMod 2) F := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let Ψ : F →ₗ[ZMod 2] Module.Dual (ZMod 2) F :=
    { toFun := fun x ↦
        { toFun := fun y ↦ Algebra.trace (ZMod 2) F (y * x)
          map_add' := fun y₁ y₂ ↦ by rw [add_mul, map_add]
          map_smul' := fun c y ↦ by rw [smul_mul_assoc, LinearMap.map_smul, RingHom.id_apply] }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp [mul_add]
      map_smul' := fun c x ↦ by
        ext y
        simp }
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨b, hb⟩ := exists_trace_mul_ne_zero hx0
    have h0 : Ψ x b = 0 := by rw [hx]; rfl
    change Algebra.trace (ZMod 2) F (b * x) = 0 at h0
    rw [mul_comm] at h0
    exact hb h0
  have hfin : Module.finrank (ZMod 2) F = Module.finrank (ZMod 2) (Module.Dual (ZMod 2) F) :=
    (Subspace.dual_finrank_eq (K := ZMod 2) (V := F)).symm
  have hbij : Function.Bijective Ψ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  exact LinearEquiv.ofBijective Ψ hbij

private lemma traceDualEquiv_apply (x y : F) :
    traceDualEquiv x y = Algebra.trace (ZMod 2) F (y * x) := by rfl

/-- Dimension complementarity for Proposition 4.1: if `[F : 𝔽₂]` is odd and `S` is `i`-compatible,
then `dim X + dim S = dim F`. -/
theorem finrank_compWZLeft_add_finrank {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    {S : Submodule (ZMod 2) F} (hS : IsICompatible i S) :
    Module.finrank (ZMod 2) (compWZLeft i S) + Module.finrank (ZMod 2) S =
      Module.finrank (ZMod 2) F := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  rcases isICompatible_iff.mp hS with ⟨T, hT⟩
  have hcard : Nat.card T = Nat.card S := by
    have hinj := (bijective_goldInvPow (F := F) hn i).injective
    change Nat.card (T : Set F) = Nat.card (S : Set F)
    rw [hT]
    exact (Nat.card_congr (Equiv.Set.imageOfInjOn (goldInvPow i) (S : Set F) hinj.injOn)).symm
  have hdimTS : Module.finrank (ZMod 2) T = Module.finrank (ZMod 2) S := by
    have h1 : Nat.card T = 2 ^ Module.finrank (ZMod 2) T := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    have h2 : Nat.card S = 2 ^ Module.finrank (ZMod 2) S := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    rw [h1, h2] at hcard
    exact Nat.pow_right_injective (by decide : 1 < 2) hcard
  let Φ : F →ₗ[ZMod 2] Module.Dual (ZMod 2) T :=
    T.subtype.dualMap.comp (traceDualEquiv (F := F)).toLinearMap
  have hker : LinearMap.ker Φ = compWZLeft i S := by
    ext x
    rw [LinearMap.mem_ker, mem_compWZLeft, LinearMap.ext_iff]
    constructor
    · intro hx s hs
      have hmem : goldInvPow i s ∈ T := by
        rw [← SetLike.mem_coe, hT]
        exact ⟨s, hs, rfl⟩
      exact hx ⟨goldInvPow i s, hmem⟩
    · intro hx ⟨t, ht⟩
      have hmem : t ∈ goldInvPow i '' (S : Set F) := by rwa [← hT]
      rcases hmem with ⟨s, hs, rfl⟩
      exact hx s hs
  have hsurj_res : Function.Surjective (T.subtype.dualMap :
      Module.Dual (ZMod 2) F →ₗ[ZMod 2] Module.Dual (ZMod 2) T) := by
    obtain ⟨p, hp⟩ := T.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype T)
    intro f
    refine ⟨f.comp p, ?_⟩
    ext t
    have hpt : p (T.subtype t) = t := LinearMap.congr_fun hp t
    change f (p (T.subtype t)) = f t
    rw [hpt]
  have hsurj : Function.Surjective Φ :=
    hsurj_res.comp (traceDualEquiv (F := F)).surjective
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Subspace.dual_finrank_eq (K := ZMod 2) (V := T), hker, hdimTS, add_comm] at hrn
  exact hrn

/-- **Proposition 4.1** (``): if $n = [F : \mathbb{F}_2]$ is odd,
$\gcd(i, n) = 1$, and $S \le F$ is an $i$-compatible subspace, then `compWZSpace i S` ($X \times S$)
is a WZ space of the Gold APN permutation $x \mapsto x^{2^i + 1}$. -/
theorem prop_comp {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {S : Submodule (ZMod 2) F} (hS : IsICompatible i S) :
    IsWZSpace (FiniteField.goldFunction (F := F) i) (compWZSpace i S) := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  rw [isWZSpace_iff]
  refine ⟨?_, fun p hp hp0 ↦ ?_⟩
  · have hprod :
        Module.finrank (ZMod 2) (compWZSpace i S) =
          Module.finrank (ZMod 2) (compWZLeft i S) + Module.finrank (ZMod 2) S := by
      rw [compWZSpace_def]
      exact (Submodule.prodEquiv (compWZLeft i S) S).finrank_eq.trans
        (Module.finrank_prod (R := ZMod 2))
    rw [hprod]
    exact finrank_compWZLeft_add_finrank hn hS
  · rw [mem_compWZSpace, mem_compWZLeft] at hp
    rw [prop_wz_test_of_ne_zero hn hi hp0, mul_comm]
    exact hp.1 p.2 hp.2

/-- Boundary case $S = \{0\}$ of Proposition 4.1: `compWZSpace i ⊥` is the trivial WZ space
$Z_{a0}$. -/
theorem compWZSpace_bot (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) :
    compWZSpace (F := F) i ⊥ = trivialWZSpaceLeft F := by
  ext p
  simp only [mem_compWZSpace, mem_compWZLeft, Submodule.mem_bot, mem_trivialWZSpaceLeft]
  constructor
  · exact And.right
  · intro hp2
    refine ⟨?_, hp2⟩
    intro s hs
    rw [hs, goldInvPow_zero hn i, zero_mul, map_zero]

/-- Boundary case $S = F$ of Proposition 4.1: `compWZSpace i ⊤` is the trivial WZ space
$Z_{0b}$. -/
theorem compWZSpace_top (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) :
    compWZSpace (F := F) i ⊤ = trivialWZSpaceRight F := by
  ext p
  simp only [mem_compWZSpace, mem_compWZLeft, Submodule.mem_top, forall_const, and_true,
    mem_trivialWZSpaceRight]
  constructor
  · intro hp1
    by_contra hx
    obtain ⟨b, hb⟩ := exists_trace_mul_ne_zero hx
    obtain ⟨s, hs⟩ := (bijective_goldInvPow (F := F) hn i).surjective b
    have h0 := hp1 s
    rw [hs, mul_comm] at h0
    exact hb h0
  · intro hp1 s
    rw [hp1, mul_zero, map_zero]

end PropComp

/-! ### 2. Proposition 4.2: $\mathbb{F}_{2^3}$-Parametrized Graph WZ Spaces -/

section PropXi

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The `𝔽₂`-linear map
$g(x) = \mu^{-(2^i+1)}(\xi \mathrm{Tr}(\mu x) + \mathrm{Tr}(\xi^{2^i}\mu x))$
defining the graph WZ space in Proposition 4.2. -/
noncomputable def xiWZMap (i : ℕ) (ξ μ : F) : F →ₗ[ZMod 2] F where
  toFun x :=
    (μ ^ (2 ^ i + 1))⁻¹ *
      (ξ * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (μ * x)) +
        algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ ^ 2 ^ i * μ * x)))
  map_add' x y := by
    simp only [mul_add, map_add]
    ring
  map_smul' c x := by
    rw [mul_smul_comm, mul_smul_comm, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul,
      smul_eq_mul, RingHom.map_mul, RingHom.map_mul, RingHom.id_apply, Algebra.smul_def]
    ring

/-- Definitional unfolding of `xiWZMap`. -/
theorem xiWZMap_def (i : ℕ) (ξ μ : F) :
    (xiWZMap i ξ μ : F → F) = fun x ↦
      (μ ^ (2 ^ i + 1))⁻¹ *
        (ξ * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (μ * x)) +
          algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ ^ 2 ^ i * μ * x))) := by rfl

/-- Evaluation of `xiWZMap`. -/
@[simp]
theorem xiWZMap_apply (i : ℕ) (ξ μ x : F) :
    xiWZMap i ξ μ x =
      (μ ^ (2 ^ i + 1))⁻¹ *
        (ξ * algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (μ * x)) +
          algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (ξ ^ 2 ^ i * μ * x))) := by rfl

/-- The graph subspace $Z = \{(x, g(x)) : x \in F\}$ of Proposition 4.2. -/
noncomputable def xiWZSpace (i : ℕ) (ξ μ : F) : Submodule (ZMod 2) (F × F) :=
  LinearMap.range ((LinearMap.id (R := ZMod 2) (M := F)).prod (xiWZMap i ξ μ))

/-- Definitional unfolding of `xiWZSpace`. -/
theorem xiWZSpace_def (i : ℕ) (ξ μ : F) :
    xiWZSpace i ξ μ =
      LinearMap.range ((LinearMap.id (R := ZMod 2) (M := F)).prod (xiWZMap i ξ μ)) := by rfl

/-- Membership in `xiWZSpace`. -/
@[simp]
theorem mem_xiWZSpace {i : ℕ} {ξ μ : F} {p : F × F} :
    p ∈ xiWZSpace i ξ μ ↔ p.2 = xiWZMap i ξ μ p.1 := by
  rw [xiWZSpace_def, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩

private lemma algebraMap_zmod_two_pow_two_pow (c : ZMod 2) (i : ℕ) :
    (algebraMap (ZMod 2) F c) ^ 2 ^ i = algebraMap (ZMod 2) F c := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · rw [map_zero, zero_pow (pow_ne_zero i two_ne_zero)]
  · rw [map_one, one_pow]

/-- Remark following Proposition 4.2: when $\xi \in \{0, 1\}$, `xiWZSpace i ξ μ` collapses to the
trivial WZ space $Z_{a0}$. -/
theorem xiWZSpace_eq_trivialWZSpaceLeft_of_zero_or_one (i : ℕ) {ξ : F}
    (hξ : ξ = 0 ∨ ξ = 1) (μ : F) :
    xiWZSpace i ξ μ = trivialWZSpaceLeft F := by
  ext p
  rw [mem_xiWZSpace, mem_trivialWZSpaceLeft, xiWZMap_apply]
  rcases hξ with rfl | rfl
  · simp [zero_pow (pow_ne_zero i two_ne_zero)]
  · simp [one_pow, add_self_eq_zero_of_algebra]

variable [Finite F]

/-- **Proposition 4.2** (``): if $n = [F : \mathbb{F}_2]$ is odd and divisible by
$3$, $\gcd(i, n) = 1$, $\xi \in \mathbb{F}_{2^3} \subseteq F$, and $\mu \in F^\times$, then
`xiWZSpace i ξ μ` is a WZ space of the Gold APN permutation $x \mapsto x^{2^i + 1}$. -/
theorem prop_xi {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (h3 : 3 ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ξ : F} (hξ : ξ ∈ IntermediateField.frobeniusPow (ZMod 2) F 3)
    {μ : F} (hμ : μ ≠ 0) :
    IsWZSpace (FiniteField.goldFunction (F := F) i) (xiWZSpace i ξ μ) := by
  rw [isWZSpace_iff]
  refine ⟨?_, fun p hp hp0 ↦ ?_⟩
  · rw [xiWZSpace_def]
    exact LinearMap.finrank_range_of_inj (fun _ _ h ↦ congrArg Prod.fst h)
  · rw [mem_xiWZSpace] at hp
    rw [prop_wz_test_of_ne_zero hn hi hp0, hp]
    set x : F := p.1
    set t₁ : ZMod 2 := Algebra.trace (ZMod 2) F (μ * x)
    set t₂ : ZMod 2 := Algebra.trace (ZMod 2) F (ξ ^ 2 ^ i * μ * x)
    set y : F := ξ * algebraMap (ZMod 2) F t₁ + algebraMap (ZMod 2) F t₂
    have hμpow : μ ^ (2 ^ i + 1) ≠ 0 := pow_ne_zero _ hμ
    have hy_eq : μ ^ (2 ^ i + 1) * xiWZMap i ξ μ x = y := by
      rw [xiWZMap_apply, mul_inv_cancel_left₀ hμpow]
    have hy_mem : y ∈ IntermediateField.frobeniusPow (ZMod 2) F 3 :=
      add_mem (mul_mem hξ (IntermediateField.algebraMap_mem _ t₁))
        (IntermediateField.algebraMap_mem _ t₂)
    have hgold : goldInvPow i (xiWZMap i ξ μ x) = μ * y ^ 2 ^ i := by
      have h1 : xiWZMap i ξ μ x = (μ ^ (2 ^ i + 1))⁻¹ * (μ ^ (2 ^ i + 1) * xiWZMap i ξ μ x) := by
        rw [inv_mul_cancel_left₀ hμpow]
      rw [h1, hy_eq, goldInvPow_mul hn i, goldInvPow_inv hn i, goldInvPow_gold hn i μ, inv_inv,
        lemma_f8_linear hn h3 hi hy_mem]
    have hypow : y ^ 2 ^ i =
        ξ ^ 2 ^ i * algebraMap (ZMod 2) F t₁ + algebraMap (ZMod 2) F t₂ := by
      rw [add_pow_two_pow_of_algebra, mul_pow,
        algebraMap_zmod_two_pow_two_pow t₁ i, algebraMap_zmod_two_pow_two_pow t₂ i]
    have hprod : x * goldInvPow i (xiWZMap i ξ μ x) =
        t₁ • (ξ ^ 2 ^ i * μ * x) + t₂ • (μ * x) := by
      rw [hgold, hypow, Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hprod, map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm t₁ t₂, add_self_eq_zero_of_algebra]

end PropXi

/-! ### 3. Proposition 4.3: Relative-Trace Subfield WZ Spaces and $m = n$ Specialization -/

section PropTraceSubfield

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

private noncomputable def traceSubfieldConstraint (i m : ℕ) :
    (F × IntermediateField.frobeniusPow (ZMod 2) F m) →ₗ[ZMod 2]
      IntermediateField.frobeniusPow (ZMod 2) F m where
  toFun ab :=
    Algebra.trace (IntermediateField.frobeniusPow (ZMod 2) F m) F ab.1 + ab.2 +
      ⟨frobPow F (-(i : ℤ)) (ab.2 : F), frobPow_mem_frobeniusPow ab.2.2 (-(i : ℤ))⟩
  map_add' ab₁ ab₂ := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, map_add, IntermediateField.coe_add]
    ring
  map_smul' c ab := by
    apply Subtype.ext
    change (Algebra.trace (IntermediateField.frobeniusPow (ZMod 2) F m) F (c • ab.1) : F) +
        ((c • ab.2 : IntermediateField.frobeniusPow (ZMod 2) F m) : F) +
        frobPow F (-(i : ℤ)) ((c • ab.2 : IntermediateField.frobeniusPow (ZMod 2) F m) : F) =
      c • ((Algebra.trace (IntermediateField.frobeniusPow (ZMod 2) F m) F ab.1 : F) +
        (ab.2 : F) + frobPow F (-(i : ℤ)) (ab.2 : F))
    have htr :
        Algebra.trace (IntermediateField.frobeniusPow (ZMod 2) F m) F (c • ab.1) =
          c • Algebra.trace (IntermediateField.frobeniusPow (ZMod 2) F m) F ab.1 := by
      have hc : c • ab.1 =
          algebraMap (ZMod 2) (IntermediateField.frobeniusPow (ZMod 2) F m) c • ab.1 :=
        (algebraMap_smul (IntermediateField.frobeniusPow (ZMod 2) F m) c ab.1).symm
      rw [hc, LinearMap.map_smul, algebraMap_smul]
    rw [htr]
    simp only [IntermediateField.coe_smul, map_smul, smul_add]

private noncomputable def traceSubfieldScale (i m : ℕ) (μ : F) :
    (F × IntermediateField.frobeniusPow (ZMod 2) F m) →ₗ[ZMod 2] (F × F) :=
  (LinearMap.mulLeft (ZMod 2) μ).prodMap
    ((LinearMap.mulLeft (ZMod 2) (μ ^ (2 ^ i + 1))).comp
      (IntermediateField.frobeniusPow (ZMod 2) F m).toSubmodule.subtype)

/-- The relative-trace subfield WZ space of Proposition 4.3:
$Z = \{(\mu a, \mu^{2^i+1} b) : a \in F,\, b \in \mathbb{F}_{2^m},\,
\mathrm{Tr}_m^n(a) = b + b^{2^{-i}}\}$. -/
noncomputable def traceSubfieldWZSpace (i m : ℕ) (μ : F) : Submodule (ZMod 2) (F × F) :=
  (LinearMap.ker (traceSubfieldConstraint (F := F) i m)).map (traceSubfieldScale (F := F) i m μ)

/-- Definitional carrier characterization of `traceSubfieldWZSpace`. -/
theorem traceSubfieldWZSpace_def (i m : ℕ) (μ : F) :
    (traceSubfieldWZSpace i m μ : Set (F × F)) =
      {p : F × F |
        ∃ (a : F) (b : IntermediateField.frobeniusPow (ZMod 2) F m),
          p = (μ * a, μ ^ (2 ^ i + 1) * (b : F)) ∧
            (Algebra.trace (IntermediateField.frobeniusPow (ZMod 2) F m) F a : F) =
              (b : F) + frobPow F (-(i : ℤ)) (b : F)} := by
  ext p
  simp only [traceSubfieldWZSpace, SetLike.mem_coe, Submodule.mem_map, LinearMap.mem_ker,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hker, rfl⟩
    refine ⟨a, b, rfl, ?_⟩
    have hcoe := congrArg Subtype.val hker
    change (Algebra.trace (IntermediateField.frobeniusPow (ZMod 2) F m) F a : F) +
        (b : F) + frobPow F (-(i : ℤ)) (b : F) = 0 at hcoe
    rw [add_assoc, add_eq_zero_iff_eq_neg, neg_eq_self_of_algebra] at hcoe
    exact hcoe
  · rintro ⟨a, b, rfl, heq⟩
    refine ⟨(a, b), ?_, rfl⟩
    apply Subtype.ext
    change (Algebra.trace (IntermediateField.frobeniusPow (ZMod 2) F m) F a : F) +
        (b : F) + frobPow F (-(i : ℤ)) (b : F) = 0
    rw [heq, add_assoc, add_self_eq_zero_of_algebra]

/-- Membership in `traceSubfieldWZSpace`. -/
@[simp]
theorem mem_traceSubfieldWZSpace {i m : ℕ} {μ : F} {p : F × F} :
    p ∈ traceSubfieldWZSpace i m μ ↔
      ∃ (a : F) (b : IntermediateField.frobeniusPow (ZMod 2) F m),
        p = (μ * a, μ ^ (2 ^ i + 1) * (b : F)) ∧
          (Algebra.trace (IntermediateField.frobeniusPow (ZMod 2) F m) F a : F) =
            (b : F) + frobPow F (-(i : ℤ)) (b : F) := by
  rw [← SetLike.mem_coe, traceSubfieldWZSpace_def, Set.mem_ofPred_eq]

/-- **Proposition 4.3** (``): if $n = [F : \mathbb{F}_2]$ is odd, $m \mid n$,
$\gcd(i, n) = 1$, and $\mu \in F^\times$, then `traceSubfieldWZSpace i m μ` is a WZ space of the
Gold APN permutation $x \mapsto x^{2^i + 1}$. -/
theorem prop_trace_subfield {i m : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hm : m ∣ Module.finrank (ZMod 2) F)
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {μ : F} (hμ : μ ≠ 0) :
    IsWZSpace (FiniteField.goldFunction (F := F) i) (traceSubfieldWZSpace i m μ) := by
  let E := IntermediateField.frobeniusPow (ZMod 2) F m
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  rw [isWZSpace_iff]
  refine ⟨?_, fun p hp hp0 ↦ ?_⟩
  · have hsurj : Function.Surjective (traceSubfieldConstraint (F := F) i m) := by
      intro e
      obtain ⟨a, ha⟩ := FiniteField.trace_surjective (K := E) (L := F) e
      refine ⟨(a, 0), ?_⟩
      apply Subtype.ext
      change (Algebra.trace E F a : F) + 0 + frobPow F (-(i : ℤ)) 0 = (e : F)
      rw [ha, map_zero, add_zero, add_zero]
    have hker_dim :
        Module.finrank (ZMod 2) (LinearMap.ker (traceSubfieldConstraint (F := F) i m)) =
          Module.finrank (ZMod 2) F := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (traceSubfieldConstraint (F := F) i m)
      have hdimE : Module.finrank (ZMod 2) E = m :=
        IntermediateField.finrank_frobeniusPow_of_dvd hm
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
        Module.finrank_prod (R := ZMod 2), hdimE] at hrn
      omega
    have hinj : Function.Injective (traceSubfieldScale (F := F) i m μ) := by
      intro ab₁ ab₂ h
      have h1 : μ * ab₁.1 = μ * ab₂.1 := congrArg Prod.fst h
      have h2 : μ ^ (2 ^ i + 1) * (ab₁.2 : F) = μ ^ (2 ^ i + 1) * (ab₂.2 : F) :=
        congrArg Prod.snd h
      exact Prod.ext (mul_left_cancel₀ hμ h1)
        (Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ hμ) h2))
    have hmap_dim :
        Module.finrank (ZMod 2) (traceSubfieldWZSpace i m μ) =
          Module.finrank (ZMod 2) (LinearMap.ker (traceSubfieldConstraint (F := F) i m)) :=
      (Submodule.equivMapOfInjective (traceSubfieldScale (F := F) i m μ) hinj
        (LinearMap.ker (traceSubfieldConstraint (F := F) i m))).symm.finrank_eq
    rw [hmap_dim, hker_dim]
  · rw [mem_traceSubfieldWZSpace] at hp
    rcases hp with ⟨a, b, rfl, htr⟩
    rw [prop_wz_test_of_ne_zero hn hi hp0]
    have hcancel :
        μ * a * goldInvPow i (μ ^ (2 ^ i + 1) * (b : F)) = a * goldInvPow i (b : F) := by
      rw [goldInvPow_mul hn i, goldInvPow_gold hn i μ]
      calc
        μ * a * (μ⁻¹ * goldInvPow i (b : F)) = (μ * μ⁻¹) * (a * goldInvPow i (b : F)) := by ring
        _ = a * goldInvPow i (b : F) := by rw [mul_inv_cancel₀ hμ, one_mul]
    rw [hcancel]
    rcases eq_or_ne (b : F) 0 with hb0 | hb0
    · rw [hb0, goldInvPow_zero hn i, mul_zero, map_zero]
    · set u : F := goldInvPow i (b : F)
      have hu0 : u ≠ 0 := by
        intro h0
        exact hb0 ((goldInvPow_eq_zero_iff hn i).mp h0)
      let uE : E := ⟨u, goldInvPow_mem_frobeniusPow hn b.2⟩
      let bInv : E := ⟨frobPow F (-(i : ℤ)) (b : F), frobPow_mem_frobeniusPow b.2 (-(i : ℤ))⟩
      have htrE : Algebra.trace E F a = b + bInv := Subtype.ext htr
      have htrans :
          Algebra.trace (ZMod 2) F (a * u) =
            Algebra.trace (ZMod 2) E (Algebra.trace E F (a * u)) :=
        (Algebra.trace_trace (R := ZMod 2) (S := E) (T := F) (a * u)).symm
      have hau : Algebra.trace E F (a * u) = uE * b + uE * bInv := by
        have hsmul : a * u = uE • a := by
          change a * (uE : F) = (uE : F) * a
          exact mul_comm a (uE : F)
        rw [hsmul, LinearMap.map_smul, smul_eq_mul, htrE, mul_add]
      have hconj : (uE * bInv) ^ 2 ^ (2 * i) = uE * b := by
        apply Subtype.ext
        change (u * frobPow F (-(i : ℤ)) (b : F)) ^ 2 ^ (2 * i) = u * (b : F)
        rw [mul_pow, ← frobPow_natCast (2 * i) (frobPow F (-(i : ℤ)) (b : F)), ← frobPow_add,
          show ((2 * i : ℕ) : ℤ) + -(i : ℤ) = (i : ℤ) by push_cast; ring, frobPow_natCast]
        apply mul_right_cancel₀ (pow_ne_zero (2 ^ i) hu0)
        have hexp : u ^ 2 ^ (2 * i) * u ^ 2 ^ i = (u ^ (2 ^ i + 1)) ^ 2 ^ i := by
          rw [← pow_mul, ← pow_add]
          congr 1
          rw [two_mul, pow_add]
          ring
        calc
          u ^ 2 ^ (2 * i) * (b : F) ^ 2 ^ i * u ^ 2 ^ i
              = (u ^ 2 ^ (2 * i) * u ^ 2 ^ i) * (b : F) ^ 2 ^ i := by ring
          _ = (u ^ (2 ^ i + 1)) ^ 2 ^ i * (b : F) ^ 2 ^ i := by rw [hexp]
          _ = ((b : F)⁻¹ * (b : F)) ^ 2 ^ i := by
            rw [goldInvPow_pow_gold hn i (b : F), mul_pow]
          _ = 1 := by rw [inv_mul_cancel₀ hb0, one_pow]
          _ = (b : F)⁻¹ * (b : F) := (inv_mul_cancel₀ hb0).symm
          _ = u ^ (2 ^ i + 1) * (b : F) := by rw [goldInvPow_pow_gold hn i (b : F)]
          _ = u * (b : F) * u ^ 2 ^ i := by rw [pow_succ]; ring
      rw [htrans, hau, map_add, ← hconj, trace_pow_two_pow (F := E) (2 * i) (uE * bInv),
        add_self_eq_zero_of_algebra]

/-- The $m = n$ specialization of Proposition 4.3:
$\{(\nu (b + b^{2^{-i}}), \nu^{2^i+1} b) : b \in F\}$. -/
noncomputable def traceFullWZSpace (i : ℕ) (ν : F) : Submodule (ZMod 2) (F × F) :=
  LinearMap.range
    (((LinearMap.mulLeft (ZMod 2) ν).comp
      (LinearMap.id + (frobPow F (-(i : ℤ))).toLinearMap)).prod
      (LinearMap.mulLeft (ZMod 2) (ν ^ (2 ^ i + 1))))

/-- Definitional unfolding of `traceFullWZSpace`. -/
theorem traceFullWZSpace_def (i : ℕ) (ν : F) :
    traceFullWZSpace i ν =
      LinearMap.range
        (((LinearMap.mulLeft (ZMod 2) ν).comp
          (LinearMap.id + (frobPow F (-(i : ℤ))).toLinearMap)).prod
          (LinearMap.mulLeft (ZMod 2) (ν ^ (2 ^ i + 1)))) := by rfl

/-- Membership in `traceFullWZSpace`. -/
@[simp]
theorem mem_traceFullWZSpace {i : ℕ} {ν : F} {p : F × F} :
    p ∈ traceFullWZSpace i ν ↔
      ∃ b : F, p = (ν * (b + frobPow F (-(i : ℤ)) b), ν ^ (2 ^ i + 1) * b) := by
  rw [traceFullWZSpace_def, LinearMap.mem_range]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩

/-- `traceFullWZSpace i ν` equals `traceSubfieldWZSpace i n ν` at $m = n = [F : \mathbb{F}_2]$. -/
theorem traceFullWZSpace_eq_traceSubfieldWZSpace (i : ℕ) (ν : F) :
    traceFullWZSpace i ν = traceSubfieldWZSpace i (Module.finrank (ZMod 2) F) ν := by
  let n := Module.finrank (ZMod 2) F
  let E := IntermediateField.frobeniusPow (ZMod 2) F n
  have hmemE : ∀ x : F, x ∈ E := fun x ↦ by
    rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]
    exact pow_two_pow_finrank x
  have hfinEF : Module.finrank E F = 1 := by
    have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
    have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
    have hmul := Module.finrank_mul_finrank (ZMod 2) E F
    have hdimE : Module.finrank (ZMod 2) E = n :=
      IntermediateField.finrank_frobeniusPow_of_dvd (dvd_refl n)
    have hpos : 0 < n := finrank_pos_of_algebra F
    rw [hdimE] at hmul
    exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using hmul)
  have htrace_id : ∀ a : F, (Algebra.trace E F a : F) = a := fun a ↦ by
    have : Module.Finite E F := Module.Finite.of_finite
    let aE : E := ⟨a, hmemE a⟩
    have ha : a = algebraMap E F aE := rfl
    rw [ha, Algebra.trace_algebraMap, hfinEF, one_smul]
    rfl
  ext p
  rw [mem_traceFullWZSpace, mem_traceSubfieldWZSpace]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨b + frobPow F (-(i : ℤ)) b, ⟨b, hmemE b⟩, rfl, ?_⟩
    exact htrace_id _
  · rintro ⟨a, b, rfl, htr⟩
    rw [htrace_id] at htr
    exact ⟨(b : F), by rw [htr]⟩

/-- When $n = [F : \mathbb{F}_2]$ is odd, $\gcd(i, n) = 1$, and $\nu \in F^\times$,
`traceFullWZSpace i ν` is a WZ space of the Gold APN permutation $x \mapsto x^{2^i + 1}$. -/
theorem isWZSpace_traceFullWZSpace {i : ℕ}
    (hn : Odd (Module.finrank (ZMod 2) F))
    (hi : Nat.Coprime i (Module.finrank (ZMod 2) F))
    {ν : F} (hν : ν ≠ 0) :
    IsWZSpace (FiniteField.goldFunction (F := F) i) (traceFullWZSpace i ν) := by
  rw [traceFullWZSpace_eq_traceSubfieldWZSpace]
  exact prop_trace_subfield hn (dvd_refl _) hi hν

end PropTraceSubfield

end Papers.arxiv_2110_15582
