module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanshu Chakraborty, S. Eswara Rao,
   "Partial classification of irreducible modules for loop-Witt algebras", arXiv:2105.03722v1,
   https://arxiv.org/abs/2105.03722. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_03722.ULQuot
public import PaperLib.Algebra.Lie.Witt.Reductive

/-!
# Central Character $\psi : B \toₐ[K] K$ and Lemma 2.1 ($D = \mathrm{span}\{T(u, r, b_1, b_2)\}$)

This module formalizes Section 3 (lines 150–179) and Lemma 2.1 (``) of
Chakraborty and Eswara Rao (`arXiv:2105.03722v1`):

* Existence of the central $K$-algebra homomorphism $\psi : B \toₐ[K] K$ (`centralChar`) such that
  $(t^0 \otimes b) \cdot v = \psi(b) v$ for all $b \in B$ and $v \in V$ (Section 3, lines 150–151),
  so $M = \ker \psi$ is a maximal ideal of $B$ and $t^r b \cdot v = \psi(b) t^r 1 \cdot v$.
* The operators $T(u, r, b_1, b_2) = t^{-r} b_1 D(u, r) b_2$ both universally in $U(\tau)/L$ (`TU`,
  `DU`) and in $\mathrm{End}_K(V)$ (`TOp4`, `DSubalg`), their Lie bracket formula (Lemma 2.1(1)),
  and irreducibility of $V_\alpha$ as a $D$-module (Lemma 2.1(2), `isIrreducible_weightSpace_DU`
  and `isIrreducible_weightSpace_DSubalg`).
* Reductive Lie algebra structure (`lemma_2_2_part1`, `lemma_2_2_part2`, Lemma 2.2).
-/

public section

namespace Papers.arxiv_2105_03722

open Derivation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section CentralCharacter

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]
  [LieModule.IsIrreducible K (LoopWitt K n B) V]

omit [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsAssociativeLoopWittModule K n B V] in
/-- For each $b \in B$, the central element $t^0 \otimes b \in Z(\tau)$ acts as a scalar on $V$
whenever $V$ admits a finite-dimensional nontrivial weight space (Section 3, lines 150–151). -/
theorem exists_central_scalar
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (b : B) :
    ∃ c : K, ∀ v : V, ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) b, v⁆ = c • v := by
  obtain ⟨lam, hlam⟩ := hwt
  have _ : FiniteDimensional K (LieModule.weightSpace V lam) := hfin lam
  let f : Module.End K V :=
    { toFun := fun v ↦ ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) b, v⁆
      map_add' := fun v₁ v₂ ↦ lie_add _ v₁ v₂
      map_smul' := fun c v ↦ lie_smul c _ v }
  have hf_comm : ∀ (x : LoopWitt K n B) (v : V), f ⁅x, v⁆ = ⁅x, f v⁆ := fun x v ↦ by
    change ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) b, ⁅x, v⁆⁆ =
      ⁅x, ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) b, v⁆⁆
    rw [leibniz_lie, ← lie_skew (LoopWitt.monomial (K := K) (0 : Fin n → ℤ) b) x,
      (LieModule.mem_maxTrivSubmodule K (LoopWitt K n B) (LoopWitt K n B) _).mp
        (LoopWitt.monomial_zero_mem_center (K := K) (n := n) b) x,
      neg_zero, zero_lie, zero_add]
  have hf_pres : ∀ v ∈ LieModule.weightSpace V lam, f v ∈ LieModule.weightSpace V lam := by
    intro v hv
    rw [LieModule.mem_weightSpace] at hv ⊢
    intro h
    rw [show ⁅h, f v⁆ = ⁅(h : LoopWitt K n B), f v⁆ from rfl, ← hf_comm,
      ← LieSubalgebra.coe_bracket_of_module (loopCartan K n B) h v, hv h, _root_.map_smul]
  let f_lam : Module.End K (LieModule.weightSpace V lam) :=
    { toFun := fun u ↦ ⟨f (u : V), hf_pres (u : V) u.2⟩
      map_add' := fun u₁ u₂ ↦ by ext; exact _root_.map_add f (u₁ : V) (u₂ : V)
      map_smul' := fun c u ↦ by ext; exact _root_.map_smul f c (u : V) }
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f_lam
  have hne_eig : f_lam.eigenspace c ≠ ⊥ := hc
  rw [Submodule.ne_bot_iff] at hne_eig
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hne_eig
  rw [Module.End.mem_eigenspace_iff] at hu₀_mem
  let E : LieSubmodule K (LoopWitt K n B) V :=
    { carrier := {v : V | f v = c • v}
      zero_mem' := by simp
      add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
        change f (v₁ + v₂) = c • (v₁ + v₂)
        rw [_root_.map_add, hv₁, hv₂, smul_add]
      smul_mem' := fun a {v} hv ↦ by
        change f (a • v) = c • (a • v)
        rw [_root_.map_smul, hv, smul_comm]
      lie_mem := fun {x v} hv ↦ by
        change f ⁅x, v⁆ = c • ⁅x, v⁆
        rw [hf_comm, hv, lie_smul] }
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    have hu₀_in : (u₀ : V) ∈ E := congrArg Subtype.val hu₀_mem
    rw [hbot, LieSubmodule.mem_bot] at hu₀_in
    exact hu₀_ne (Subtype.ext hu₀_in)
  have hE_top : E = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top E).resolve_left hE_ne
  refine ⟨c, fun v ↦ ?_⟩
  have hv_in : v ∈ E := by rw [hE_top]; trivial
  exact hv_in

/-- The central $K$-algebra homomorphism $\psi : B \toₐ[K] K$ such that
$(t^0 \otimes b) \cdot v = \psi(b) v$ for all $b \in B$ and $v \in V$ (Section 3, line 151). -/
noncomputable def centralChar
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    B →ₐ[K] K :=
  have hN : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  let raw : B → K := fun b ↦ Classical.choose (exists_central_scalar hwt hfin b)
  have hraw : ∀ (b : B) (v : V),
      ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) b, v⁆ = raw b • v :=
    fun b ↦ Classical.choose_spec (exists_central_scalar hwt hfin b)
  have hinj : ∀ {c₁ c₂ : K}, (∀ v : V, c₁ • v = c₂ • v) → c₁ = c₂ := by
    intro c₁ c₂ hEq
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact smul_left_injective K hv (hEq v)
  { toFun := raw
    map_one' := hinj fun v ↦ by rw [← hraw 1 v, monomial_zero_one_lie, one_smul]
    map_mul' := fun b₁ b₂ ↦ hinj fun v ↦ by
      rw [← hraw (b₁ * b₂) v, ← zero_add (0 : Fin n → ℤ), ← monomial_lie_monomial_lie,
        hraw b₂ v, lie_smul, hraw b₁ v, smul_smul, mul_comm]
    map_zero' := hinj fun v ↦ by
      rw [← hraw 0 v, LoopWitt.monomial_zero_right, zero_lie, zero_smul]
    map_add' := fun b₁ b₂ ↦ hinj fun v ↦ by
      rw [← hraw (b₁ + b₂) v, LoopWitt.monomial_def, LoopWitt.tmul_add_right, add_lie,
        ← LoopWitt.monomial_def, ← LoopWitt.monomial_def, hraw b₁ v, hraw b₂ v, add_smul]
    commutes' := fun c ↦ hinj fun v ↦ by
      rw [← hraw (algebraMap K B c) v, Algebra.algebraMap_eq_smul_one, LoopWitt.monomial_def,
        LoopWitt.tmul_smul_right, smul_lie, ← LoopWitt.monomial_def, monomial_zero_one_lie,
        Algebra.algebraMap_self, RingHom.id_apply] }

theorem monomial_zero_lie_eq_smul
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (b : B) (v : V) :
    ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) b, v⁆ = centralChar hwt hfin b • v :=
  Classical.choose_spec (exists_central_scalar hwt hfin b) v

/-- Equation (253) of `arXiv:2105.03722`: $t^s b \cdot v = \psi(b) t^s 1 \cdot v$ for all
$s \in \mathbb{Z}^n$, $b \in B$, and $v \in V$. -/
theorem monomial_lie_eq_smul_one
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (s : Fin n → ℤ) (b : B) (v : V) :
    ⁅LoopWitt.monomial (K := K) s b, v⁆ =
      centralChar hwt hfin b • ⁅LoopWitt.monomial (K := K) s (1 : B), v⁆ := by
  have h1 : LoopWitt.monomial (K := K) (s + 0) (1 * b) = LoopWitt.monomial (K := K) s b := by
    rw [add_zero, one_mul]
  rw [← h1, ← monomial_lie_monomial_lie, monomial_zero_lie_eq_smul, lie_smul]

/-- The kernel $M = \ker \psi$ of the central character $\psi : B \toₐ[K] K$ is a maximal ideal
of $B$ (Section 3, line 151). -/
theorem centralChar_ker_isMaximal
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam)) :
    (RingHom.ker (centralChar hwt hfin).toRingHom).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (centralChar hwt hfin).toRingHom fun c ↦
    ⟨algebraMap K B c, (centralChar hwt hfin).commutes c⟩

end CentralCharacter

section OperatorsBasic

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]

/-- The endomorphism $T(u, r, b_1, b_2) = t^{-r} b_1 D(u, r) b_2 \in \mathrm{End}_K(V)$
(Section 3, line 155). -/
noncomputable def TOp4 (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) : Module.End K V where
  toFun v := ⁅LoopWitt.monomial (K := K) (-r) b₁, ⁅LoopWitt.deriv u r b₂, v⁆⁆
  map_add' v₁ v₂ := by rw [lie_add, lie_add]
  map_smul' c v := by rw [lie_smul, lie_smul]; rfl

@[simp] theorem TOp4_apply (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) (v : V) :
    TOp4 u r b₁ b₂ v = ⁅LoopWitt.monomial (K := K) (-r) b₁, ⁅LoopWitt.deriv u r b₂, v⁆⁆ := by
  rfl

theorem TOp4_zero_left (r : Fin n → ℤ) (b₁ b₂ : B) :
    TOp4 (V := V) (0 : Fin n → K) r b₁ b₂ = 0 := by
  ext v; simp

theorem TOp4_add_left (u v : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    TOp4 (V := V) (u + v) r b₁ b₂ = TOp4 u r b₁ b₂ + TOp4 v r b₁ b₂ := by
  ext x
  simp only [TOp4_apply, LoopWitt.deriv_add_left, add_lie, lie_add, LinearMap.add_apply]

theorem TOp4_smul_left (c : K) (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    TOp4 (V := V) (c • u) r b₁ b₂ = c • TOp4 u r b₁ b₂ := by
  ext x
  simp only [TOp4_apply, LoopWitt.deriv_smul_left, smul_lie, lie_smul, LinearMap.smul_apply]

theorem TOp4_add_b₁ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₁' b₂ : B) :
    TOp4 (V := V) u r (b₁ + b₁') b₂ = TOp4 u r b₁ b₂ + TOp4 u r b₁' b₂ := by
  ext x
  simp only [TOp4_apply, LoopWitt.monomial_def, LoopWitt.tmul_add_right, add_lie,
    LinearMap.add_apply]

theorem TOp4_smul_b₁ (c : K) (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    TOp4 (V := V) u r (c • b₁) b₂ = c • TOp4 u r b₁ b₂ := by
  ext x
  simp only [TOp4_apply, LoopWitt.monomial_def, LoopWitt.tmul_smul_right, smul_lie,
    LinearMap.smul_apply]

theorem TOp4_add_b₂ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ b₂' : B) :
    TOp4 (V := V) u r b₁ (b₂ + b₂') = TOp4 u r b₁ b₂ + TOp4 u r b₁ b₂' := by
  ext x
  simp only [TOp4_apply, LoopWitt.deriv_add_right, add_lie, lie_add, LinearMap.add_apply]

theorem TOp4_smul_b₂ (c : K) (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    TOp4 (V := V) u r b₁ (c • b₂) = c • TOp4 u r b₁ b₂ := by
  ext x
  simp only [TOp4_apply, LoopWitt.deriv_smul_right, smul_lie, lie_smul, LinearMap.smul_apply]

/-- Helper identity for commuting `LoopWitt.deriv` past `LoopWitt.monomial` on `V`. -/
theorem deriv_lie_monomial_lie (u : Fin n → K) (r s : Fin n → ℤ) (b₁ b₂ : B) (v : V) :
    ⁅LoopWitt.deriv u r b₁, ⁅LoopWitt.monomial (K := K) s b₂, v⁆⁆ =
      (u ⬝ᵥ fun i ↦ (s i : K)) • ⁅LoopWitt.monomial (K := K) (r + s) (b₁ * b₂), v⁆ +
        ⁅LoopWitt.monomial (K := K) s b₂, ⁅LoopWitt.deriv u r b₁, v⁆⁆ := by
  rw [leibniz_lie, LoopWitt.lie_deriv_monomial, smul_lie]

end OperatorsBasic

section OperatorsAndLemma21

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- **Lemma 2.1(1)** (`` of `arXiv:2105.03722`): Lie bracket of $T(u, r, b_1, b_2)$
and $T(v, s, b_3, b_4)$ in $\mathrm{End}_K(V)$. -/
theorem lie_TOp4 (u v : Fin n → K) (r s : Fin n → ℤ) (b₁ b₂ b₃ b₄ : B) :
    ⁅TOp4 (V := V) u r b₁ b₂, TOp4 (V := V) v s b₃ b₄⁆ =
      TOp4 (V := V) ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
          (r + s) (b₁ * b₃) (b₂ * b₄) -
        (u ⬝ᵥ fun i ↦ (s i : K)) • TOp4 (V := V) v s (b₁ * b₂ * b₃) b₄ +
        (v ⬝ᵥ fun i ↦ (r i : K)) • TOp4 (V := V) u r (b₁ * b₃ * b₄) b₂ := by
  ext x
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  simp only [TOp4_apply]
  have h1 : ⁅LoopWitt.monomial (K := K) (-r) b₁, ⁅LoopWitt.deriv u r b₂,
      ⁅LoopWitt.monomial (K := K) (-s) b₃, ⁅LoopWitt.deriv v s b₄, x⁆⁆⁆⁆ =
      (u ⬝ᵥ fun i ↦ ((-s) i : K)) •
        ⁅LoopWitt.monomial (K := K) (-r + (r + -s)) (b₁ * (b₂ * b₃)),
          ⁅LoopWitt.deriv v s b₄, x⁆⁆ +
      ⁅LoopWitt.monomial (K := K) (-r + -s) (b₁ * b₃),
        ⁅LoopWitt.deriv u r b₂, ⁅LoopWitt.deriv v s b₄, x⁆⁆⁆ := by
    rw [deriv_lie_monomial_lie, lie_add, lie_smul, monomial_lie_monomial_lie,
      monomial_lie_monomial_lie]
  have h2 : ⁅LoopWitt.monomial (K := K) (-s) b₃, ⁅LoopWitt.deriv v s b₄,
      ⁅LoopWitt.monomial (K := K) (-r) b₁, ⁅LoopWitt.deriv u r b₂, x⁆⁆⁆⁆ =
      (v ⬝ᵥ fun i ↦ ((-r) i : K)) •
        ⁅LoopWitt.monomial (K := K) (-s + (s + -r)) (b₃ * (b₄ * b₁)),
          ⁅LoopWitt.deriv u r b₂, x⁆⁆ +
      ⁅LoopWitt.monomial (K := K) (-s + -r) (b₃ * b₁),
        ⁅LoopWitt.deriv v s b₄, ⁅LoopWitt.deriv u r b₂, x⁆⁆⁆ := by
    rw [deriv_lie_monomial_lie, lie_add, lie_smul, monomial_lie_monomial_lie,
      monomial_lie_monomial_lie]
  rw [h1, h2]
  have hu_neg : (u ⬝ᵥ fun i ↦ ((-s) i : K)) = -(u ⬝ᵥ fun i ↦ (s i : K)) := by
    simp [dotProduct, Finset.sum_neg_distrib]
  have hv_neg : (v ⬝ᵥ fun i ↦ ((-r) i : K)) = -(v ⬝ᵥ fun i ↦ (r i : K)) := by
    simp [dotProduct, Finset.sum_neg_distrib]
  have hr1 : -r + (r + -s) = -s := by abel
  have hr2 : -s + (s + -r) = -r := by abel
  have hrs : -r + -s = -(r + s) := by abel
  have hsr : -s + -r = -(r + s) := by abel
  have hb1 : b₁ * (b₂ * b₃) = b₁ * b₂ * b₃ := by ring
  have hb2 : b₃ * (b₄ * b₁) = b₁ * b₃ * b₄ := by ring
  have hb3 : b₃ * b₁ = b₁ * b₃ := mul_comm _ _
  rw [hu_neg, hv_neg, hr1, hr2, hrs, hsr, hb1, hb2, hb3]
  have hleib : ⁅LoopWitt.deriv u r b₂, ⁅LoopWitt.deriv v s b₄, x⁆⁆ -
      ⁅LoopWitt.deriv v s b₄, ⁅LoopWitt.deriv u r b₂, x⁆⁆ =
      ⁅LoopWitt.deriv ((u ⬝ᵥ fun i ↦ (s i : K)) • v - (v ⬝ᵥ fun i ↦ (r i : K)) • u)
        (r + s) (b₂ * b₄), x⁆ := by
    rw [leibniz_lie, LoopWitt.lie_deriv, add_sub_cancel_right]
  calc -(u ⬝ᵥ fun i ↦ (s i : K)) •
          ⁅LoopWitt.monomial (K := K) (-s) (b₁ * b₂ * b₃), ⁅LoopWitt.deriv v s b₄, x⁆⁆ +
        ⁅LoopWitt.monomial (K := K) (-(r + s)) (b₁ * b₃),
          ⁅LoopWitt.deriv u r b₂, ⁅LoopWitt.deriv v s b₄, x⁆⁆⁆ -
        (-(v ⬝ᵥ fun i ↦ (r i : K)) •
          ⁅LoopWitt.monomial (K := K) (-r) (b₁ * b₃ * b₄), ⁅LoopWitt.deriv u r b₂, x⁆⁆ +
          ⁅LoopWitt.monomial (K := K) (-(r + s)) (b₁ * b₃),
            ⁅LoopWitt.deriv v s b₄, ⁅LoopWitt.deriv u r b₂, x⁆⁆⁆)
      = ⁅LoopWitt.monomial (K := K) (-(r + s)) (b₁ * b₃),
          ⁅LoopWitt.deriv u r b₂, ⁅LoopWitt.deriv v s b₄, x⁆⁆ -
            ⁅LoopWitt.deriv v s b₄, ⁅LoopWitt.deriv u r b₂, x⁆⁆⁆ -
        (u ⬝ᵥ fun i ↦ (s i : K)) •
          ⁅LoopWitt.monomial (K := K) (-s) (b₁ * b₂ * b₃), ⁅LoopWitt.deriv v s b₄, x⁆⁆ +
        (v ⬝ᵥ fun i ↦ (r i : K)) •
          ⁅LoopWitt.monomial (K := K) (-r) (b₁ * b₃ * b₄), ⁅LoopWitt.deriv u r b₂, x⁆⁆ := by
        rw [lie_sub, neg_smul, neg_smul]
        abel
    _ = _ := by rw [hleib]

end OperatorsAndLemma21

/-- The Lie subalgebra $D = \mathrm{span}_K \{T(u, r, b_1, b_2) : u \in K^n, r \in \mathbb{Z}^n,
b_1, b_2 \in B\} \le \mathrm{End}_K(V)$ (Section 3, line 155 and Lemma 2.1(1)). -/
noncomputable def DSubalg (K : Type*) (n : ℕ) (B : Type*) (V : Type*)
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
    [IsAssociativeLoopWittModule K n B V] :
    LieSubalgebra K (Module.End K V) where
  toSubmodule := Submodule.span K {f : Module.End K V |
    ∃ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B), TOp4 u r b₁ b₂ = f}
  lie_mem' := by
    intro f g hf hg
    induction hf using Submodule.span_induction with
    | zero => simp
    | add f₁ f₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c f₁ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih
    | mem _ hf₀ =>
      rcases hf₀ with ⟨u, r, b₁, b₂, rfl⟩
      induction hg using Submodule.span_induction with
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c g₁ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
      | mem _ hg₀ =>
        rcases hg₀ with ⟨v, s, b₃, b₄, rfl⟩
        rw [lie_TOp4]
        refine Submodule.add_mem _
          (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
        · exact Submodule.subset_span ⟨_, r + s, b₁ * b₃, b₂ * b₄, rfl⟩
        · exact Submodule.subset_span ⟨v, s, b₁ * b₂ * b₃, b₄, rfl⟩
        · exact Submodule.subset_span ⟨u, r, b₁ * b₃ * b₄, b₂, rfl⟩

theorem TOp4_mem_DSubalg {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
    [IsAssociativeLoopWittModule K n B V]
    (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    TOp4 (V := V) u r b₁ b₂ ∈ DSubalg K n B V :=
  Submodule.subset_span ⟨u, r, b₁, b₂, rfl⟩

theorem toSubmodule_DSubalg_eq (K : Type*) (n : ℕ) (B : Type*) (V : Type*)
    [CommRing K] [CommRing B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
    [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
    [IsAssociativeLoopWittModule K n B V] :
    (DSubalg K n B V).toSubmodule = Submodule.span K {f : Module.End K V |
      ∃ (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B), TOp4 u r b₁ b₂ = f} := by
  dsimp [DSubalg]

section DSubalgProperties

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

/-- Every $T(u, r, b_1, b_2)$ commutes with $H \otimes 1$ (`loopCartan K n B`), hence preserves
every Cartan weight space $V_{\lambda_\alpha}$ (Section 3, line 176). -/
theorem TOp4_mem_weightSpace [Nontrivial B] (α : Fin n → K)
    (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B)
    {v : V} (hv : v ∈ LieModule.weightSpace V (loopCartanWeight K n B α)) :
    TOp4 u r b₁ b₂ v ∈ LieModule.weightSpace V (loopCartanWeight K n B α) := by
  rw [LieModule.mem_weightSpace] at hv ⊢
  intro h
  obtain ⟨h₀, hh₀⟩ := (loopCartanEquiv K n B).surjective h
  have hh₀' : h = toLoopCartan K n B h₀ := hh₀.symm.trans (loopCartanEquiv_apply K n B h₀)
  subst hh₀'
  have h1 := hv (toLoopCartan K n B h₀)
  rw [LieSubalgebra.coe_bracket_of_module, coe_toLoopCartan] at h1 ⊢
  obtain ⟨c, w, hcw⟩ := mem_wittSemiDirectCartan_iff.mp h₀.2
  have hh₀_eq : h₀ = ⟨c • wittMonomial 0 + wittSemiDirectDeriv w 0, hcw ▸ h₀.2⟩ :=
    Subtype.ext hcw.symm
  have hcomm : ⁅LoopWitt.tmul h₀.1 (1 : B), TOp4 u r b₁ b₂ v⁆ =
      TOp4 u r b₁ b₂ ⁅LoopWitt.tmul h₀.1 (1 : B), v⁆ := by
    rw [hh₀_eq, LoopWitt.tmul_add_left, LoopWitt.tmul_smul_left,
      ← LoopWitt.monomial_def (K := K) (0 : Fin n → ℤ) (1 : B),
      ← LoopWitt.deriv_def (K := K) w (0 : Fin n → ℤ) (1 : B),
      add_lie, smul_lie, add_lie, smul_lie, _root_.map_add, _root_.map_smul]
    congr 1
    · congr 1
      change ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B),
          ⁅LoopWitt.monomial (K := K) (-r) b₁, ⁅LoopWitt.deriv u r b₂, v⁆⁆⁆ =
        ⁅LoopWitt.monomial (K := K) (-r) b₁,
          ⁅LoopWitt.deriv u r b₂, ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B), v⁆⁆⁆
      have hinner : ⁅LoopWitt.deriv u r b₂,
          ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B), v⁆⁆ =
          ⁅LoopWitt.monomial (K := K) (0 : Fin n → ℤ) (1 : B),
            ⁅LoopWitt.deriv u r b₂, v⁆⁆ := by
        rw [deriv_lie_monomial_lie]; simp
      rw [hinner, monomial_lie_monomial_lie, monomial_lie_monomial_lie, zero_add, add_zero,
        one_mul, mul_one]
    · change ⁅LoopWitt.deriv w 0 (1 : B),
          ⁅LoopWitt.monomial (K := K) (-r) b₁, ⁅LoopWitt.deriv u r b₂, v⁆⁆⁆ =
        ⁅LoopWitt.monomial (K := K) (-r) b₁,
          ⁅LoopWitt.deriv u r b₂, ⁅LoopWitt.deriv w 0 (1 : B), v⁆⁆⁆
      have hinner : ⁅LoopWitt.deriv w 0 (1 : B), ⁅LoopWitt.deriv u r b₂, v⁆⁆ =
          (w ⬝ᵥ fun i ↦ (r i : K)) • ⁅LoopWitt.deriv u r b₂, v⁆ +
            ⁅LoopWitt.deriv u r b₂, ⁅LoopWitt.deriv w 0 (1 : B), v⁆⁆ := by
        rw [leibniz_lie, LoopWitt.lie_deriv, zero_add, one_mul]
        have hdot0 : (u ⬝ᵥ fun i ↦ ((0 : Fin n → ℤ) i : K)) = 0 := by simp
        rw [hdot0, zero_smul, sub_zero, LoopWitt.deriv_smul_left, smul_lie]
      rw [deriv_lie_monomial_lie, zero_add, one_mul, hinner, lie_add, lie_smul,
        ← add_assoc, ← add_smul]
      have hneg_dot : (w ⬝ᵥ fun i ↦ ((-r) i : K)) + (w ⬝ᵥ fun i ↦ (r i : K)) = 0 := by
        simp [dotProduct]
      rw [hneg_dot, zero_smul, zero_add]
  rw [hcomm, h1, _root_.map_smul]

/-- Restriction of `DSubalg K n B V` to `LieModule.weightSpace V (loopCartanWeight K n B α)`. -/
noncomputable def DToEndWeightSpace [Nontrivial B] (α : Fin n → K) :
    DSubalg K n B V →ₗ⁅K⁆ Module.End K (LieModule.weightSpace V (loopCartanWeight K n B α)) where
  toFun f :=
    { toFun := fun u ↦ ⟨f.1 (u : V), by
        rcases f with ⟨f₀, hmem⟩
        induction hmem using Submodule.span_induction with
        | zero => simp
        | add f₁ f₂ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
        | smul c f₁ _ ih => exact Submodule.smul_mem _ c ih
        | mem _ hf₀ =>
          rcases hf₀ with ⟨w, r, b₁, b₂, rfl⟩
          exact TOp4_mem_weightSpace α w r b₁ b₂ u.2⟩
      map_add' := fun u₁ u₂ ↦ by ext; exact _root_.map_add f.1 (u₁ : V) (u₂ : V)
      map_smul' := fun c u ↦ by ext; exact _root_.map_smul f.1 c (u : V) }
  map_add' f₁ f₂ := by ext u; rfl
  map_smul' c f := by ext u; rfl
  map_lie' {f₁ f₂} := by ext u; rfl

@[simp] theorem DToEndWeightSpace_apply [Nontrivial B] (α : Fin n → K)
    (f : DSubalg K n B V) (u : LieModule.weightSpace V (loopCartanWeight K n B α)) :
    ((DToEndWeightSpace α f u : LieModule.weightSpace V (loopCartanWeight K n B α)) : V) =
      f.1 (u : V) := by
  rfl

/-- **Lemma 2.1(2)** (`` of `arXiv:2105.03722`): for an irreducible associative
$\tau$-module $V$ with finite-dimensional weight spaces, $V_\alpha$ is an irreducible $D$-module. -/
theorem isIrreducible_weightSpace_DSubalg
    [IsAlgClosed K] [Nontrivial B]
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
    let _ : LieRingModule (DSubalg K n B V)
        (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
      LieRingModule.compLieHom _ (DToEndWeightSpace α)
    let _ : LieModule K (DSubalg K n B V)
        (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
      LieModule.compLieHom _ (DToEndWeightSpace α)
    LieModule.IsIrreducible K (DSubalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  let _ : LieRingModule (DSubalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieRingModule.compLieHom _ (DToEndWeightSpace α)
  let _ : LieModule K (DSubalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.compLieHom _ (DToEndWeightSpace α)
  let W₀ := LieModule.weightSpace V (loopCartanWeight K n B α)
  let W : (Fin n → ℤ) → Submodule K V := fun m ↦
    (LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K)))).toSubmodule
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hdir
  have hntW₀ : Nontrivial W₀ := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hd_ne : e.symm v₀ ≠ 0 := fun h ↦ hv₀ (by
      have h' : e (e.symm v₀) = 0 := congrArg e h
      rwa [e.apply_symm_apply] at h')
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, e.symm v₀ m₀ ≠ 0 := by
      by_contra! h; exact hd_ne (DFinsupp.ext h)
    exact ⟨⟨(loopWittWeightSpaceEquiv (V := V) α m₀).symm (e.symm v₀ m₀), 0, fun h ↦ hm₀ (by
      have h' := congrArg (loopWittWeightSpaceEquiv (V := V) α m₀) h
      simpa using h')⟩⟩
  refine
    { exists_pair_ne := by
        obtain ⟨u, hu⟩ := exists_ne (0 : W₀)
        refine ⟨⊥, ⊤, fun h ↦ hu ?_⟩
        have hm : u ∈ (⊥ : LieSubmodule K (DSubalg K n B V) W₀) := by rw [h]; trivial
        rwa [LieSubmodule.mem_bot] at hm
      eq_bot_or_eq_top := fun N₀ ↦ ?_ }
  by_cases hN₀ : N₀ = ⊥
  · exact Or.inl hN₀
  · right
    obtain ⟨u₀, hu₀N₀, hu₀_ne⟩ :=
      (Submodule.ne_bot_iff N₀.toSubmodule).mp ((LieSubmodule.toSubmodule_eq_bot N₀).not.mpr hN₀)
    have hu₀V_ne : (u₀ : V) ≠ 0 := Subtype.coe_ne_coe.mpr hu₀_ne
    let S : Submodule K V :=
      Submodule.span K {w : V | ∃ (m : Fin n → ℤ) (u : W₀),
        u ∈ N₀ ∧ ⁅LoopWitt.monomial (K := K) m (1 : B), (u : V)⁆ = w}
    have hgen : ∀ (m : Fin n → ℤ) (u : W₀), u ∈ N₀ →
        ⁅LoopWitt.monomial (K := K) m (1 : B), (u : V)⁆ ∈ S := fun m u hu ↦
      Submodule.subset_span ⟨m, u, hu, rfl⟩
    let L : LieSubmodule K (LoopWitt K n B) V :=
      { toSubmodule := S
        lie_mem := fun {x w} hw ↦ by
          induction x using LoopWitt.induction_on with
          | zero => simp
          | add x₁ x₂ hx₁ hx₂ => rw [add_lie]; exact S.add_mem hx₁ hx₂
          | tmul X b =>
            induction hw using Submodule.span_induction with
            | zero => simp
            | add w₁ w₂ _ _ ih₁ ih₂ => rw [lie_add]; exact S.add_mem ih₁ ih₂
            | smul c w₁ _ ih => rw [lie_smul]; exact S.smul_mem c ih
            | mem _ hgen₀ =>
              rcases hgen₀ with ⟨m, u, hu, rfl⟩
              have heqX : X = wittInl X.left + wittInr X.right := by ext <;> simp
              rw [heqX, LoopWitt.tmul_add_left, add_lie]
              refine S.add_mem ?_ ?_
              · induction X.left using AddMonoidAlgebra.induction_linear with
                | zero =>
                  rw [wittInl_zero, LoopWitt.tmul_zero_left, zero_lie]
                  exact S.zero_mem
                | add a₁ a₂ ha₁ ha₂ =>
                  rw [wittInl_add, LoopWitt.tmul_add_left, add_lie]; exact S.add_mem ha₁ ha₂
                | single r c =>
                  rw [show AddMonoidAlgebra.single r c = c • AddMonoidAlgebra.single r (1 : K) by
                    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], wittInl_smul,
                    LoopWitt.tmul_smul_left, smul_lie, ← wittMonomial_def, ← LoopWitt.monomial_def]
                  refine S.smul_mem c ?_
                  rw [monomial_lie_monomial_lie, monomial_lie_eq_smul_one hwt hfin, mul_one]
                  exact S.smul_mem _ (hgen (r + m) u hu)
              · rw [eq_sum_smul_wittBasisDeriv_zero X.right]
                have hsum : ∀ F : Finset (Fin n),
                    ⁅LoopWitt.tmul (wittInr (∑ i ∈ F,
                        (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                          X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                          wittBasisDeriv (K := K) i 0)) b,
                      ⁅LoopWitt.monomial (K := K) m (1 : B), (u : V)⁆⁆ ∈ S := fun F ↦ by
                  induction F using Finset.cons_induction with
                  | empty =>
                    rw [Finset.sum_empty, wittInr_zero, LoopWitt.tmul_zero_left, zero_lie]
                    exact S.zero_mem
                  | cons i F _ ih =>
                    rw [Finset.sum_cons, wittInr_add, LoopWitt.tmul_add_left, add_lie]
                    refine S.add_mem ?_ ih
                    set g : AddMonoidAlgebra K (Fin n → ℤ) :=
                      AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                        X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)
                    induction g using AddMonoidAlgebra.induction_linear with
                    | zero =>
                      rw [zero_smul, wittInr_zero, LoopWitt.tmul_zero_left, zero_lie]
                      exact S.zero_mem
                    | add f₁ f₂ hf₁ hf₂ =>
                      rw [add_smul, wittInr_add, LoopWitt.tmul_add_left, add_lie]
                      exact S.add_mem hf₁ hf₂
                    | single r c =>
                      have hsingle :
                          (AddMonoidAlgebra.single r c) • wittBasisDeriv (K := K) i 0 =
                            c • wittDeriv (Pi.single i (1 : K)) r := by
                        rw [show AddMonoidAlgebra.single r c =
                              c • AddMonoidAlgebra.single r (1 : K) by
                            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], smul_assoc,
                          single_smul_wittBasisDeriv, add_zero, one_smul, wittBasisDeriv_def]
                      rw [hsingle, wittInr_smul, LoopWitt.tmul_smul_left, smul_lie,
                        ← wittSemiDirectDeriv_def, ← LoopWitt.deriv_def]
                      refine S.smul_mem c ?_
                      change ⁅LoopWitt.deriv (Pi.single i (1 : K)) r b,
                        ⁅LoopWitt.monomial (K := K) m (1 : B), (u : V)⁆⁆ ∈ S
                      rw [deriv_lie_monomial_lie, mul_one,
                        monomial_lie_eq_smul_one hwt hfin]
                      refine S.add_mem (S.smul_mem _ (S.smul_mem _ (hgen (r + m) u hu))) ?_
                      let d₁ : DSubalg K n B V :=
                        ⟨TOp4 (Pi.single i (1 : K)) r 1 b, TOp4_mem_DSubalg _ r 1 b⟩
                      let u₁ : W₀ := ⁅d₁, u⁆
                      have hu₁N₀ : u₁ ∈ N₀ := N₀.lie_mem hu
                      have hu₁_val : (u₁ : V) =
                          ⁅LoopWitt.monomial (K := K) (-r) (1 : B),
                            ⁅LoopWitt.deriv (Pi.single i (1 : K)) r b, (u : V)⁆⁆ :=
                        rfl
                      have hshift : ⁅LoopWitt.deriv (Pi.single i (1 : K)) r b, (u : V)⁆ =
                          ⁅LoopWitt.monomial (K := K) r (1 : B), (u₁ : V)⁆ := by
                        rw [hu₁_val, monomial_lie_monomial_lie, add_neg_cancel, mul_one,
                          monomial_zero_one_lie]
                      rw [hshift, monomial_lie_monomial_lie, mul_one]
                      exact hgen (m + r) u₁ hu₁N₀
                have heq_univ :
                    (∑ i : Fin n,
                      (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                        X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                        wittBasisDeriv (K := K) i 0) =
                    ∑ i ∈ Finset.univ,
                      (AddMonoidAlgebra.single (-Pi.single i 1 : Fin n → ℤ) (1 : K) *
                        X.right (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1)) •
                        wittBasisDeriv (K := K) i 0 := rfl
                rw [heq_univ]
                exact hsum Finset.univ }
    have hL_ne : L ≠ ⊥ := by
      intro hbot
      have hu₀_in : (u₀ : V) ∈ L := by
        have h0 := hgen (0 : Fin n → ℤ) u₀ hu₀N₀
        rwa [monomial_zero_one_lie] at h0
      rw [hbot, LieSubmodule.mem_bot] at hu₀_in
      exact hu₀V_ne hu₀_in
    have hL_top : L = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top L).resolve_left hL_ne
    ext u
    simp only [LieSubmodule.mem_top, iff_true]
    have hu_in : (u : V) ∈ L := by rw [hL_top]; trivial
    have hproj : ∀ w ∈ S,
        (DirectSum.toModule K (Fin n → ℤ) W₀
          (fun m ↦ (loopWittWeightSpaceEquiv (V := V) α m).symm.toLinearMap))
          (e.symm w) ∈ N₀ := by
      intro w hw
      induction hw using Submodule.span_induction with
      | zero => simp
      | add w₁ w₂ _ _ ih₁ ih₂ =>
        rw [_root_.map_add, _root_.map_add]; exact N₀.add_mem ih₁ ih₂
      | smul c w₁ _ ih =>
        rw [_root_.map_smul, _root_.map_smul]; exact N₀.smul_mem c ih
      | mem _ hgen₀ =>
        rcases hgen₀ with ⟨m, u', hu', rfl⟩
        have hmem_m : ⁅LoopWitt.monomial (K := K) m (1 : B), (u' : V)⁆ ∈ W m :=
          monomial_one_lie_mem_weightSpace u'.2 m
        let wm : W m := ⟨⁅LoopWitt.monomial (K := K) m (1 : B), (u' : V)⁆, hmem_m⟩
        have hcoe : e (DirectSum.of (fun i ↦ ↥(W i)) m wm) = (wm : V) := by
          change DirectSum.coeLinearMap W (DirectSum.of (fun i ↦ ↥(W i)) m wm) = (wm : V)
          exact DirectSum.coeLinearMap_of W m wm
        have hsymm : e.symm (wm : V) = DirectSum.of (fun i ↦ ↥(W i)) m wm :=
          e.symm_apply_eq.mpr hcoe.symm
        change (DirectSum.toModule K (Fin n → ℤ) W₀
          (fun k ↦ (loopWittWeightSpaceEquiv (V := V) α k).symm.toLinearMap))
          (e.symm (wm : V)) ∈ N₀
        rw [hsymm, ← DirectSum.lof_eq_of (R := K)]
        erw [DirectSum.toModule_lof]
        have heq_u' : (loopWittWeightSpaceEquiv (V := V) α m).symm wm = u' := by
          apply (loopWittWeightSpaceEquiv (V := V) α m).injective
          rw [LinearEquiv.apply_symm_apply]
          apply Subtype.ext
          rw [loopWittWeightSpaceEquiv_apply]
        dsimp only [LinearEquiv.coe_coe]
        rwa [heq_u']
    have h0 : α + (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : K)) = α := by ext; simp
    have hu0 : (u : V) ∈ W (0 : Fin n → ℤ) := by
      change (u : V) ∈ LieModule.weightSpace V
        (loopCartanWeight K n B (α + fun i ↦ ((0 : Fin n → ℤ) i : K)))
      rw [h0]; exact u.2
    let uW : W (0 : Fin n → ℤ) := ⟨(u : V), hu0⟩
    have hcoe0 : e (DirectSum.of (fun i ↦ ↥(W i)) (0 : Fin n → ℤ) uW) = (u : V) := by
      change DirectSum.coeLinearMap W
        (DirectSum.of (fun i ↦ ↥(W i)) (0 : Fin n → ℤ) uW) = (u : V)
      exact DirectSum.coeLinearMap_of W (0 : Fin n → ℤ) uW
    have hsymm0 : e.symm (u : V) = DirectSum.of (fun i ↦ ↥(W i)) (0 : Fin n → ℤ) uW :=
      e.symm_apply_eq.mpr hcoe0.symm
    have hres := hproj (u : V) hu_in
    rw [hsymm0, ← DirectSum.lof_eq_of (R := K)] at hres
    erw [DirectSum.toModule_lof] at hres
    have heq_u : (loopWittWeightSpaceEquiv (V := V) α (0 : Fin n → ℤ)).symm uW = u := by
      apply Subtype.ext
      rw [loopWittWeightSpaceEquiv_symm_apply, neg_zero, monomial_zero_one_lie]
    dsimp only [LinearEquiv.coe_coe] at hres
    rwa [heq_u] at hres

end DSubalgProperties

section UniversalDUBridge

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

@[simp] theorem ulQuotToEnd_TU (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    ulQuotToEnd V (TU (K := K) u r b₁ b₂) = TOp4 (V := V) u r b₁ b₂ := by
  ext v
  rw [TU_def, _root_.map_mul, mul_apply_eq_comp, ulQuotToEnd_ulι, ulQuotToEnd_ulι,
    LieModule.toEnd_apply_apply, LieModule.toEnd_apply_apply, TOp4_apply]

theorem ulQuotToEnd_mem_DSubalg {x : ULQuot K n B} (hx : x ∈ DU K n B) :
    ulQuotToEnd V x ∈ DSubalg K n B V := by
  rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_DU_eq] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [_root_.map_add]; exact add_mem ih₁ ih₂
  | smul c _ _ ih => rw [_root_.map_smul]; exact Submodule.smul_mem _ c ih
  | mem _ hx₀ =>
    rcases hx₀ with ⟨u, r, b₁, b₂, rfl⟩
    rw [ulQuotToEnd_TU]
    exact TOp4_mem_DSubalg u r b₁ b₂

/-- Canonical surjective Lie algebra homomorphism from the universal subalgebra
$D \le U(\tau)/L$ onto `DSubalg K n B V ≤ Module.End K V`. -/
noncomputable def duToDSubalg : DU K n B →ₗ⁅K⁆ DSubalg K n B V where
  toFun x := ⟨ulQuotToEnd V x.1, ulQuotToEnd_mem_DSubalg x.2⟩
  map_add' x y := Subtype.ext (_root_.map_add (ulQuotToEnd V) x.1 y.1)
  map_smul' c x := Subtype.ext (_root_.map_smul (ulQuotToEnd V) c x.1)
  map_lie' {x y} := Subtype.ext (by
    change ulQuotToEnd V (x.1 * y.1 - y.1 * x.1) =
      ulQuotToEnd V x.1 * ulQuotToEnd V y.1 - ulQuotToEnd V y.1 * ulQuotToEnd V x.1
    rw [map_sub, _root_.map_mul, _root_.map_mul])

@[simp] theorem duToDSubalg_TU (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    duToDSubalg (V := V) ⟨TU u r b₁ b₂, TU_mem_DU u r b₁ b₂⟩ =
      ⟨TOp4 u r b₁ b₂, TOp4_mem_DSubalg u r b₁ b₂⟩ :=
  Subtype.ext (ulQuotToEnd_TU u r b₁ b₂)

theorem duToDSubalg_surjective :
    Function.Surjective (duToDSubalg (K := K) (n := n) (B := B) (V := V)) := by
  rintro ⟨f, hf⟩
  suffices h : ∀ g ∈ (DSubalg K n B V).toSubmodule,
      ∃ x : DU K n B, (duToDSubalg (V := V) x : Module.End K V) = g by
    obtain ⟨x, hx⟩ := h f hf
    exact ⟨x, Subtype.ext hx⟩
  intro g hg
  rw [toSubmodule_DSubalg_eq] at hg
  induction hg using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨x₁, hx₁⟩
    rcases ih₂ with ⟨x₂, hx₂⟩
    refine ⟨x₁ + x₂, ?_⟩
    rw [_root_.map_add]
    change (duToDSubalg (V := V) x₁ : Module.End K V) +
      (duToDSubalg (V := V) x₂ : Module.End K V) = _
    rw [hx₁, hx₂]
  | smul c _ _ ih =>
    rcases ih with ⟨x, hx⟩
    refine ⟨c • x, ?_⟩
    rw [_root_.map_smul]
    change c • (duToDSubalg (V := V) x : Module.End K V) = _
    rw [hx]
  | mem _ hf₀ =>
    rcases hf₀ with ⟨u, r, b₁, b₂, rfl⟩
    exact ⟨⟨TU u r b₁ b₂, TU_mem_DU u r b₁ b₂⟩,
      congrArg Subtype.val (duToDSubalg_TU (V := V) u r b₁ b₂)⟩

end UniversalDUBridge

section UniversalDUAction

variable {K : Type*} {n : ℕ} {B : Type*} {V : Type*}
  [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup V] [Module K V]
  [Module (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [IsScalarTower K (AddMonoidAlgebra K (Fin n → ℤ) ⊗[K] B) V]
  [LieRingModule (LoopWitt K n B) V] [LieModule K (LoopWitt K n B) V]
  [IsAssociativeLoopWittModule K n B V]

theorem TU_mem_weightSpace [Nontrivial B] (α : Fin n → K)
    (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B)
    {v : V} (hv : v ∈ LieModule.weightSpace V (loopCartanWeight K n B α)) :
    ulQuotToEnd V (TU u r b₁ b₂) v ∈ LieModule.weightSpace V (loopCartanWeight K n B α) := by
  rw [ulQuotToEnd_TU]
  exact TOp4_mem_weightSpace α u r b₁ b₂ hv

/-- Action of $D \le U(\tau)/L$ on the Cartan weight space $V_\alpha$ (Section 3, line 176). -/
noncomputable def DUToEndWeightSpace [Nontrivial B] (α : Fin n → K) :
    DU K n B →ₗ⁅K⁆ Module.End K (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
  (DToEndWeightSpace α).comp (duToDSubalg (V := V))

@[simp] theorem DUToEndWeightSpace_TU [Nontrivial B] (α : Fin n → K)
    (u : Fin n → K) (r : Fin n → ℤ) (b₁ b₂ : B) :
    DUToEndWeightSpace (V := V) α ⟨TU u r b₁ b₂, TU_mem_DU u r b₁ b₂⟩ =
      DToEndWeightSpace α ⟨TOp4 u r b₁ b₂, TOp4_mem_DSubalg u r b₁ b₂⟩ := by
  simp [DUToEndWeightSpace]

/-- **Lemma 2.1(2)** (`` of `arXiv:2105.03722`): for an irreducible associative
$\tau$-module $V$ with finite-dimensional weight spaces, $V_\alpha$ is an irreducible module for
$D \le U(\tau)/L$. -/
theorem isIrreducible_weightSpace_DU
    [IsAlgClosed K] [Nontrivial B]
    [LieModule.IsIrreducible K (LoopWitt K n B) V]
    (hwt : ∃ lam : Module.Dual K (loopCartan K n B), Nontrivial (LieModule.weightSpace V lam))
    (hfin : ∀ lam : Module.Dual K (loopCartan K n B),
      FiniteDimensional K (LieModule.weightSpace V lam))
    (α : Fin n → K)
    (hdir : DirectSum.IsInternal
      (fun m : Fin n → ℤ ↦
        LieModule.weightSpace V (loopCartanWeight K n B (α + fun i ↦ (m i : K))))) :
    have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
    let _ : LieRingModule (DU K n B)
        (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
      LieRingModule.compLieHom _ (DUToEndWeightSpace (V := V) α)
    let _ : LieModule K (DU K n B)
        (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
      LieModule.compLieHom _ (DUToEndWeightSpace (V := V) α)
    LieModule.IsIrreducible K (DU K n B)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) := by
  have _ : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (LoopWitt K n B) V
  let _ : LieRingModule (DU K n B)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieRingModule.compLieHom _ (DUToEndWeightSpace (V := V) α)
  let _ : LieModule K (DU K n B)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.compLieHom _ (DUToEndWeightSpace (V := V) α)
  let _ : LieRingModule (DSubalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieRingModule.compLieHom _ (DToEndWeightSpace α)
  let _ : LieModule K (DSubalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.compLieHom _ (DToEndWeightSpace α)
  have hirr : LieModule.IsIrreducible K (DSubalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    isIrreducible_weightSpace_DSubalg hwt hfin α hdir
  have _ : Nontrivial (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    LieModule.nontrivial_of_isIrreducible K (DSubalg K n B V) _
  refine
    { exists_pair_ne := by
        obtain ⟨u, hu⟩ := exists_ne (0 : LieModule.weightSpace V (loopCartanWeight K n B α))
        refine ⟨⊥, ⊤, fun h ↦ hu ?_⟩
        have hm : u ∈ (⊥ : LieSubmodule K (DU K n B)
            (LieModule.weightSpace V (loopCartanWeight K n B α))) := by rw [h]; trivial
        rwa [LieSubmodule.mem_bot] at hm
      eq_bot_or_eq_top := fun N ↦ ?_ }
  let N' : LieSubmodule K (DSubalg K n B V)
      (LieModule.weightSpace V (loopCartanWeight K n B α)) :=
    { toSubmodule := N.toSubmodule
      lie_mem := fun {f u} hu ↦ by
        obtain ⟨x, rfl⟩ := duToDSubalg_surjective (V := V) f
        exact N.lie_mem (x := x) hu }
  rcases hirr.eq_bot_or_eq_top N' with hbot | htop
  · left; ext u; exact SetLike.ext_iff.mp hbot u
  · right; ext u; exact SetLike.ext_iff.mp htop u

end UniversalDUAction

section Lemma22

/-- **Lemma 2.2(1)** (`` of `arXiv:2105.03722v1`, citing Humphreys [3]):
any Lie subalgebra $L \subseteq \mathfrak{gl}(V)$ acting irreducibly on a finite-dimensional
vector space $V$ over an algebraically closed field $K$ of characteristic zero is reductive
(`LieAlgebra.HasCentralRadical K L`) and has center of dimension at most $1$. -/
theorem lemma_2_2_part1 {K V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (L : LieSubalgebra K (Module.End K V)) [LieModule.IsIrreducible K L V] :
    LieAlgebra.HasCentralRadical K L ∧ Module.finrank K (LieAlgebra.center K L) ≤ 1 :=
  LieSubalgebra.isReductive_and_finrank_center_le_one_of_isIrreducible L

/-- **Lemma 2.2(2)** (`` of `arXiv:2105.03722v1`, citing Humphreys [3]):
every finite-dimensional reductive Lie algebra $L$ over a field $K$ of characteristic zero splits
as $L = Z(L) \oplus [L, L]$ with semisimple derived algebra $[L, L]$. -/
theorem lemma_2_2_part2 (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.HasCentralRadical K L] :
    IsCompl (LieAlgebra.center K L) (LieAlgebra.derivedSeries K L 1) ∧
      LieAlgebra.IsSemisimple K (LieAlgebra.derivedSeries K L 1) :=
  LieAlgebra.isCompl_center_derivedSeries_and_isSemisimple K L

end Lemma22

end Papers.arxiv_2105_03722
