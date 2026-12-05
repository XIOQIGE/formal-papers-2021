module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Odd-Dimensional Heisenberg Lie Algebra Model ($\mathfrak{h}_{2m+1}$)

This module constructs the `(2m + 1)`-dimensional Heisenberg Lie algebra `OddHeisenberg R m`
($\mathfrak{h}_{2m+1}$) over an arbitrary commutative ring `R`, together with basis-bracket
transport lemmas for extending `Module.Basis.equiv` to Lie algebra isomorphisms, structural
invariants, universal basis recognition, and non-isomorphism across distinct parameters `m ≠ m'`,
proved under standard Lean axioms:

1. **Basis-bracket transport**: `basis_equiv_map_lie` and `basis_equiv_map_lie_of_lt` extend a
   basis-induced linear equivalence `b₁.equiv b₂ (Equiv.refl ι)` to a Lie algebra isomorphism
   from bracket preservation on basis pairs.
2. **The `(2m + 1)`-dimensional Heisenberg Lie algebra `OddHeisenberg R m`**: free of rank
   `2 * m + 1` on `genX R m i`, `genY R m i` (`i : Fin m`), and central `genZ R m`, with
   `⁅genX R m i, genY R m i⁆ = genZ R m` and all other generator brackets zero. Over a field `K`,
   its center has dimension `1`, for `1 ≤ m` its derived ideal has dimension `1`, it is 2-step
   nilpotent and solvable, for `m = 1` it is isomorphic to `TauCeti.heisenberg R`, and
   `OddHeisenberg K m` is isomorphic to `OddHeisenberg K m'` iff `m = m'`.

## Main declarations

- `Papers.arxiv_2108_08159.basis_equiv_map_lie`,
  `Papers.arxiv_2108_08159.basis_equiv_map_lie_of_lt`.
- `Papers.arxiv_2108_08159.OddHeisenberg`,
  `Papers.arxiv_2108_08159.OddHeisenberg.genX`,
  `Papers.arxiv_2108_08159.OddHeisenberg.genY`,
  `Papers.arxiv_2108_08159.OddHeisenberg.genZ`,
  `Papers.arxiv_2108_08159.OddHeisenberg.toFunLinearEquiv`,
  `Papers.arxiv_2108_08159.OddHeisenberg.basis`,
  `Papers.arxiv_2108_08159.OddHeisenberg.finrank_eq`.
- `Papers.arxiv_2108_08159.OddHeisenberg.mem_derivedSeries_one_iff`,
  `Papers.arxiv_2108_08159.OddHeisenberg.derivedSeries_one_toSubmodule_eq_span_genZ`,
  `Papers.arxiv_2108_08159.OddHeisenberg.finrank_derivedSeries_one`,
  `Papers.arxiv_2108_08159.OddHeisenberg.derivedSeries_two_eq_bot`,
  `Papers.arxiv_2108_08159.OddHeisenberg.lowerCentralSeries_two_eq_bot`,
  `Papers.arxiv_2108_08159.OddHeisenberg.mem_center_iff`,
  `Papers.arxiv_2108_08159.OddHeisenberg.center_toSubmodule_eq_span_genZ`,
  `Papers.arxiv_2108_08159.OddHeisenberg.finrank_center`.
- `Papers.arxiv_2108_08159.OddHeisenberg.lieEquivTauCetiHeisenberg`,
  `Papers.arxiv_2108_08159.OddHeisenberg.lieEquivOfBasis`,
  `Papers.arxiv_2108_08159.nonempty_oddHeisenberg_lieEquiv_iff`.

## Source correspondence

In `HieuVuHoa_Ver10.tex` (`arXiv:2108.08159`):
- Theorem 3.6 item (1) (lines 547–552):
  `Papers.arxiv_2108_08159.OddHeisenberg`,
  `Papers.arxiv_2108_08159.OddHeisenberg.lieEquivTauCetiHeisenberg`,
  `Papers.arxiv_2108_08159.OddHeisenberg.lieEquivOfBasis`,
  `Papers.arxiv_2108_08159.nonempty_oddHeisenberg_lieEquiv_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open LieAlgebra

/-! ### Extending basis linear equivalences to `LieEquiv` -/

/-- If `b₁.equiv b₂ (Equiv.refl ι)` preserves Lie brackets on all basis pairs `(b₁ i, b₁ j)`, then
it preserves Lie brackets on all elements of `L₁`. -/
theorem basis_equiv_map_lie {R L₁ L₂ ι : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
    (b₁ : Module.Basis ι R L₁) (b₂ : Module.Basis ι R L₂)
    (h : ∀ i j : ι, b₁.equiv b₂ (Equiv.refl ι) ⁅b₁ i, b₁ j⁆ = ⁅b₂ i, b₂ j⁆) (x y : L₁) :
    b₁.equiv b₂ (Equiv.refl ι) ⁅x, y⁆ =
      ⁅b₁.equiv b₂ (Equiv.refl ι) x, b₁.equiv b₂ (Equiv.refl ι) y⁆ := by
  let e : L₁ ≃ₗ[R] L₂ := b₁.equiv b₂ (Equiv.refl ι)
  have he (i : ι) : e (b₁ i) = b₂ i := by simp [e]
  have hleft (i : ι) (z : L₁) : e ⁅b₁ i, z⁆ = ⁅b₂ i, e z⁆ := by
    have hlin : e.toLinearMap ∘ₗ ad R L₁ (b₁ i) = ad R L₂ (b₂ i) ∘ₗ e.toLinearMap :=
      b₁.ext fun j ↦ by
        change e ⁅b₁ i, b₁ j⁆ = ⁅b₂ i, e (b₁ j)⁆
        rw [he j]
        exact h i j
    exact LinearMap.congr_fun hlin z
  have hright : e.toLinearMap ∘ₗ ad R L₁ y = ad R L₂ (e y) ∘ₗ e.toLinearMap :=
    b₁.ext fun i ↦ by
      change e ⁅y, b₁ i⁆ = ⁅e y, e (b₁ i)⁆
      rw [he i, ← lie_skew, map_neg, hleft i y, lie_skew]
  have hyx : e ⁅y, x⁆ = ⁅e y, e x⁆ := LinearMap.congr_fun hright x
  change e ⁅x, y⁆ = ⁅e x, e y⁆
  rw [← lie_skew, map_neg, hyx, lie_skew]

/-- Over a linearly ordered index type `ι`, if `b₁.equiv b₂ (Equiv.refl ι)` preserves Lie brackets
on strictly ordered basis pairs `i < j`, then it preserves Lie brackets everywhere. -/
theorem basis_equiv_map_lie_of_lt {R L₁ L₂ ι : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [LinearOrder ι]
    (b₁ : Module.Basis ι R L₁) (b₂ : Module.Basis ι R L₂)
    (h : ∀ i j : ι, i < j → b₁.equiv b₂ (Equiv.refl ι) ⁅b₁ i, b₁ j⁆ = ⁅b₂ i, b₂ j⁆)
    (x y : L₁) :
    b₁.equiv b₂ (Equiv.refl ι) ⁅x, y⁆ =
      ⁅b₁.equiv b₂ (Equiv.refl ι) x, b₁.equiv b₂ (Equiv.refl ι) y⁆ :=
  basis_equiv_map_lie b₁ b₂ (fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact h i j hij
    · simp
    · rw [← lie_skew, map_neg, h j i hji, lie_skew]) x y

/-! ### The `(2m + 1)`-dimensional Heisenberg Lie algebra (`OddHeisenberg R m`) -/

/-- **The `(2m + 1)`-dimensional Heisenberg Lie algebra** ($\mathfrak{h}_{2m+1}$) over `R`.
Elements consist of coordinate tuples `x, y : Fin m → R` and a central coordinate `z : R`, with
bracket `⁅u, v⁆ = ⟨0, 0, ∑ i, (u.x i * v.y i - u.y i * v.x i)⟩`. -/
@[ext]
structure OddHeisenberg (R : Type*) (m : ℕ) where
  /-- Coordinates along the first Lagrangian generators `x_1, …, x_m`. -/
  x : Fin m → R
  /-- Coordinates along the dual Lagrangian generators `y_1, …, y_m`. -/
  y : Fin m → R
  /-- Coordinate along the central generator `z`. -/
  z : R

namespace OddHeisenberg

section ModuleStructure

/-- Componentwise scalar multiplication on `OddHeisenberg R m`. -/
instance {S R : Type*} {m : ℕ} [SMul S R] : SMul S (OddHeisenberg R m) :=
  ⟨fun s u ↦ ⟨s • u.x, s • u.y, s • u.z⟩⟩

@[simp, grind =] theorem smul_x {S R : Type*} {m : ℕ} [SMul S R] (s : S) (u : OddHeisenberg R m) :
    (s • u).x = s • u.x := rfl
@[simp, grind =] theorem smul_y {S R : Type*} {m : ℕ} [SMul S R] (s : S) (u : OddHeisenberg R m) :
    (s • u).y = s • u.y := rfl
@[simp, grind =] theorem smul_z {S R : Type*} {m : ℕ} [SMul S R] (s : S) (u : OddHeisenberg R m) :
    (s • u).z = s • u.z := rfl

variable {R : Type*} [AddCommGroup R] {m : ℕ}

/-- Zero element of `OddHeisenberg R m`. -/
instance : Zero (OddHeisenberg R m) := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `OddHeisenberg R m`. -/
instance : Add (OddHeisenberg R m) := ⟨fun u v ↦ ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩⟩
/-- Componentwise negation on `OddHeisenberg R m`. -/
instance : Neg (OddHeisenberg R m) := ⟨fun u ↦ ⟨-u.x, -u.y, -u.z⟩⟩
/-- Componentwise subtraction on `OddHeisenberg R m`. -/
instance : Sub (OddHeisenberg R m) := ⟨fun u v ↦ ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩⟩

@[simp, grind =] theorem zero_x : (0 : OddHeisenberg R m).x = 0 := rfl
@[simp, grind =] theorem zero_y : (0 : OddHeisenberg R m).y = 0 := rfl
@[simp, grind =] theorem zero_z : (0 : OddHeisenberg R m).z = 0 := rfl
@[simp, grind =] theorem add_x (u v : OddHeisenberg R m) : (u + v).x = u.x + v.x := rfl
@[simp, grind =] theorem add_y (u v : OddHeisenberg R m) : (u + v).y = u.y + v.y := rfl
@[simp, grind =] theorem add_z (u v : OddHeisenberg R m) : (u + v).z = u.z + v.z := rfl
@[simp, grind =] theorem neg_x (u : OddHeisenberg R m) : (-u).x = -u.x := rfl
@[simp, grind =] theorem neg_y (u : OddHeisenberg R m) : (-u).y = -u.y := rfl
@[simp, grind =] theorem neg_z (u : OddHeisenberg R m) : (-u).z = -u.z := rfl
@[simp, grind =] theorem sub_x (u v : OddHeisenberg R m) : (u - v).x = u.x - v.x := rfl
@[simp, grind =] theorem sub_y (u v : OddHeisenberg R m) : (u - v).y = u.y - v.y := rfl
@[simp, grind =] theorem sub_z (u v : OddHeisenberg R m) : (u - v).z = u.z - v.z := rfl

/-- Componentwise additive commutative group structure on `OddHeisenberg R m`. -/
instance : AddCommGroup (OddHeisenberg R m) :=
  Function.Injective.addCommGroup (fun u : OddHeisenberg R m ↦ (u.x, u.y, u.z))
    (fun u v h ↦ by
      cases u; cases v; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `OddHeisenberg R m`. -/
instance {S : Type*} [Semiring S] [Module S R] : Module S (OddHeisenberg R m) where
  one_smul u := by ext <;> simp
  mul_smul r s u := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r u v := by ext <;> simp [smul_add]
  add_smul r s u := by ext <;> simp [add_smul]
  zero_smul u := by ext <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The symplectic central-extension Lie bracket on `OddHeisenberg R m`. -/
instance : Bracket (OddHeisenberg R m) (OddHeisenberg R m) where
  bracket u v := ⟨0, 0, ∑ i : Fin m, (u.x i * v.y i - u.y i * v.x i)⟩

@[simp, grind =] theorem lie_x (u v : OddHeisenberg R m) : ⁅u, v⁆.x = 0 := rfl
@[simp, grind =] theorem lie_y (u v : OddHeisenberg R m) : ⁅u, v⁆.y = 0 := rfl
@[simp, grind =] theorem lie_z (u v : OddHeisenberg R m) :
    ⁅u, v⁆.z = ∑ i : Fin m, (u.x i * v.y i - u.y i * v.x i) := rfl

/-- Lie ring structure on `OddHeisenberg R m`. -/
instance : LieRing (OddHeisenberg R m) where
  add_lie u v w := by
    ext i
    · simp
    · simp
    · simp only [lie_z, add_x, add_y, add_z, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  lie_add u v w := by
    ext i
    · simp
    · simp
    · simp only [lie_z, add_x, add_y, add_z, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  lie_self u := by ext <;> simp [mul_comm]
  leibniz_lie u v w := by ext <;> simp

/-- `R`-Lie algebra structure on `OddHeisenberg R m`. -/
instance : LieAlgebra R (OddHeisenberg R m) where
  lie_smul r u v := by
    ext
    · simp
    · simp
    · simp only [lie_z, smul_x, smul_y, smul_z, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable (R m)

/-- The `i`-th generator `x_i` of `OddHeisenberg R m`. -/
def genX (i : Fin m) : OddHeisenberg R m := ⟨Pi.single i 1, 0, 0⟩
/-- The `i`-th generator `y_i` of `OddHeisenberg R m`. -/
def genY (i : Fin m) : OddHeisenberg R m := ⟨0, Pi.single i 1, 0⟩
/-- The central generator `z` of `OddHeisenberg R m`. -/
def genZ : OddHeisenberg R m := ⟨0, 0, 1⟩

theorem genX_def (i : Fin m) : genX R m i = ⟨Pi.single i 1, 0, 0⟩ := rfl
theorem genY_def (i : Fin m) : genY R m i = ⟨0, Pi.single i 1, 0⟩ := rfl
theorem genZ_def : genZ R m = ⟨0, 0, 1⟩ := rfl

@[simp, grind =] theorem genX_x (i : Fin m) : (genX R m i).x = Pi.single i 1 := rfl
@[simp, grind =] theorem genX_y (i : Fin m) : (genX R m i).y = 0 := rfl
@[simp, grind =] theorem genX_z (i : Fin m) : (genX R m i).z = 0 := rfl
@[simp, grind =] theorem genY_x (i : Fin m) : (genY R m i).x = 0 := rfl
@[simp, grind =] theorem genY_y (i : Fin m) : (genY R m i).y = Pi.single i 1 := rfl
@[simp, grind =] theorem genY_z (i : Fin m) : (genY R m i).z = 0 := rfl
@[simp, grind =] theorem genZ_x : (genZ R m).x = 0 := rfl
@[simp, grind =] theorem genZ_y : (genZ R m).y = 0 := rfl
@[simp, grind =] theorem genZ_z : (genZ R m).z = 1 := rfl

/-- Every bracket in `OddHeisenberg R m` is a scalar multiple of `genZ R m`. -/
theorem lie_eq_smul_genZ (u v : OddHeisenberg R m) :
    ⁅u, v⁆ = (∑ i : Fin m, (u.x i * v.y i - u.y i * v.x i)) • genZ R m := by
  ext <;> simp

@[simp] theorem lie_genX_genY (i j : Fin m) :
    ⁅genX R m i, genY R m j⁆ = if i = j then genZ R m else 0 := by
  rw [lie_eq_smul_genZ]
  simp only [genX_x, genY_y, genX_y, genY_x, Pi.zero_apply, zero_mul, sub_zero, Pi.single_apply,
    ite_mul, one_mul]
  by_cases h : i = j
  · subst h; simp
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_zero, zero_smul]
    intro k _
    split_ifs with hki hkj
    · exact absurd (hki.symm.trans hkj) h
    · rfl
    · rfl

@[simp] theorem lie_genY_genX (i j : Fin m) :
    ⁅genY R m i, genX R m j⁆ = if i = j then -genZ R m else 0 := by
  rw [← lie_skew, lie_genX_genY]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji]

@[simp] theorem lie_genX_genX (i j : Fin m) : ⁅genX R m i, genX R m j⁆ = 0 := by ext <;> simp
@[simp] theorem lie_genY_genY (i j : Fin m) : ⁅genY R m i, genY R m j⁆ = 0 := by ext <;> simp
@[simp] theorem genZ_lie (u : OddHeisenberg R m) : ⁅genZ R m, u⁆ = 0 := by ext <;> simp
@[simp] theorem lie_genZ (u : OddHeisenberg R m) : ⁅u, genZ R m⁆ = 0 := by ext <;> simp

/-- Coordinate `R`-linear equivalence
`OddHeisenberg R m ≃ₗ[R] ((Fin m ⊕ Fin m) ⊕ Unit → R)`. -/
def toFunLinearEquiv : OddHeisenberg R m ≃ₗ[R] ((Fin m ⊕ Fin m) ⊕ Unit → R) where
  toFun u := Sum.elim (Sum.elim u.x u.y) (fun _ ↦ u.z)
  invFun f := ⟨fun i ↦ f (Sum.inl (Sum.inl i)), fun i ↦ f (Sum.inl (Sum.inr i)), f (Sum.inr ())⟩
  left_inv _ := rfl
  right_inv f := by ext idx; rcases idx with (i | i) | ⟨⟩ <;> rfl
  map_add' _ _ := by ext idx; rcases idx with (i | i) | ⟨⟩ <;> rfl
  map_smul' _ _ := by ext idx; rcases idx with (i | i) | ⟨⟩ <;> rfl

theorem toFunLinearEquiv_def (u : OddHeisenberg R m) :
    toFunLinearEquiv R m u = Sum.elim (Sum.elim u.x u.y) (fun _ ↦ u.z) := rfl
@[simp, grind =] theorem toFunLinearEquiv_apply_inl_inl (u : OddHeisenberg R m) (i : Fin m) :
    toFunLinearEquiv R m u (Sum.inl (Sum.inl i)) = u.x i := rfl
@[simp, grind =] theorem toFunLinearEquiv_apply_inl_inr (u : OddHeisenberg R m) (i : Fin m) :
    toFunLinearEquiv R m u (Sum.inl (Sum.inr i)) = u.y i := rfl
@[simp, grind =] theorem toFunLinearEquiv_apply_inr (u : OddHeisenberg R m) (p : Unit) :
    toFunLinearEquiv R m u (Sum.inr p) = u.z := rfl
@[simp, grind =] theorem toFunLinearEquiv_symm_apply (f : (Fin m ⊕ Fin m) ⊕ Unit → R) :
    (toFunLinearEquiv R m).symm f =
      ⟨fun i ↦ f (Sum.inl (Sum.inl i)), fun i ↦ f (Sum.inl (Sum.inr i)), f (Sum.inr ())⟩ := rfl

/-- Canonical `R`-basis of `OddHeisenberg R m` indexed by `(Fin m ⊕ Fin m) ⊕ Unit`. -/
noncomputable def basis : Module.Basis ((Fin m ⊕ Fin m) ⊕ Unit) R (OddHeisenberg R m) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv R m)

theorem basis_def : basis R m = Module.Basis.ofEquivFun (toFunLinearEquiv R m) := rfl
@[simp] theorem basis_equivFun : (basis R m).equivFun = toFunLinearEquiv R m :=
  Module.Basis.equivFun_ofEquivFun _
@[simp] theorem basis_inl_inl (i : Fin m) : basis R m (Sum.inl (Sum.inl i)) = genX R m i := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext j <;> simp [Pi.single_apply, eq_comm]
@[simp] theorem basis_inl_inr (i : Fin m) : basis R m (Sum.inl (Sum.inr i)) = genY R m i := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext j <;> simp [Pi.single_apply, eq_comm]
@[simp] theorem basis_inr (p : Unit) : basis R m (Sum.inr p) = genZ R m := by
  rw [basis, Module.Basis.coe_ofEquivFun]; ext <;> simp

/-- `OddHeisenberg R m` is a free `R`-module. -/
instance : Module.Free R (OddHeisenberg R m) := Module.Free.of_equiv (toFunLinearEquiv R m).symm
/-- `OddHeisenberg R m` is a finite `R`-module. -/
instance : Module.Finite R (OddHeisenberg R m) := Module.Finite.equiv (toFunLinearEquiv R m).symm
/-- `OddHeisenberg R m` is nontrivial whenever `R` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (OddHeisenberg R m) :=
  (toFunLinearEquiv R m).symm.injective.nontrivial

/-- `OddHeisenberg R m` has rank `2 * m + 1` over any commutative ring satisfying the strong rank
condition. -/
@[simp] theorem finrank_eq [StrongRankCondition R] :
    Module.finrank R (OddHeisenberg R m) = 2 * m + 1 := by
  rw [(toFunLinearEquiv R m).finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun R _)]
  simp [two_mul]

variable {R m}

private lemma x_and_y_eq_zero_of_mem_derivedSeries_one {u : OddHeisenberg R m}
    (hu : u ∈ derivedSeries R (OddHeisenberg R m) 1) : u.x = 0 ∧ u.y = 0 := by
  rw [← LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
    derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
  refine Submodule.span_induction (p := fun w _ ↦ w.x = 0 ∧ w.y = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨a, -, b, -, rfl⟩; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rintro a b _ _ ⟨hax, hay⟩ ⟨hbx, hby⟩; simp [hax, hay, hbx, hby]
  · rintro r a _ ⟨hax, hay⟩; simp [hax, hay]

/-- For `1 ≤ m`, an element of `OddHeisenberg R m` lies in the first derived ideal if and only if
its `x` and `y` coordinates vanish. -/
theorem mem_derivedSeries_one_iff (hm : 1 ≤ m) (u : OddHeisenberg R m) :
    u ∈ derivedSeries R (OddHeisenberg R m) 1 ↔ u.x = 0 ∧ u.y = 0 := by
  refine ⟨x_and_y_eq_zero_of_mem_derivedSeries_one, fun ⟨hx, hy⟩ ↦ ?_⟩
  let i₀ : Fin m := ⟨0, hm⟩
  have hu : u = u.z • ⁅genX R m i₀, genY R m i₀⁆ := by ext <;> simp [hx, hy]
  rw [hu, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial)

/-- Exact coordinate characterization of the center of `OddHeisenberg R m`. -/
theorem mem_center_iff (u : OddHeisenberg R m) :
    u ∈ center R (OddHeisenberg R m) ↔ u.x = 0 ∧ u.y = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hu
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa [Pi.single_apply] using congrArg z (hu (genY R m i))
    · exact neg_eq_zero.mp (by simpa [Pi.single_apply] using congrArg z (hu (genX R m i)))
  · rintro ⟨hx, hy⟩ v; ext <;> simp [hx, hy]

variable (R)

/-- For `1 ≤ m`, the first derived ideal of `OddHeisenberg R m` is spanned by `genZ R m`. -/
theorem derivedSeries_one_toSubmodule_eq_span_genZ {m : ℕ} (hm : 1 ≤ m) :
    (derivedSeries R (OddHeisenberg R m) 1).toSubmodule = R ∙ genZ R m := by
  ext u
  rw [LieSubmodule.mem_toSubmodule, mem_derivedSeries_one_iff hm, Submodule.mem_span_singleton]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨u.z, by ext <;> simp [hx, hy]⟩, by rintro ⟨c, rfl⟩; simp⟩

/-- For `1 ≤ m`, the first derived ideal of `OddHeisenberg R m` is linearly isomorphic to `R`. -/
def derivedSeriesOneEquiv {m : ℕ} (hm : 1 ≤ m) : derivedSeries R (OddHeisenberg R m) 1 ≃ₗ[R] R where
  toFun u := u.1.z
  invFun r := ⟨r • genZ R m, (mem_derivedSeries_one_iff hm _).mpr (by simp)⟩
  left_inv u := Subtype.ext <| by
    obtain ⟨hx, hy⟩ := (mem_derivedSeries_one_iff hm u.1).mp u.2; ext <;> simp [hx, hy]
  right_inv r := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over any field `K` and `1 ≤ m`, the first derived ideal of `OddHeisenberg K m` has
dimension `1`. -/
theorem finrank_derivedSeries_one (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank K (derivedSeries K (OddHeisenberg K m) 1) = 1 := by
  rw [(derivedSeriesOneEquiv K hm).finrank_eq, Module.finrank_self]

variable (m)

/-- The second derived ideal of `OddHeisenberg R m` vanishes for all `m`. -/
theorem derivedSeries_two_eq_bot : derivedSeries R (OddHeisenberg R m) 2 = ⊥ := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
  intro u hu v _
  obtain ⟨hux, huy⟩ := x_and_y_eq_zero_of_mem_derivedSeries_one hu
  ext <;> simp [hux, huy]

/-- `OddHeisenberg R m` is solvable (of derived length at most `2`). -/
instance instIsSolvable : LieAlgebra.IsSolvable (OddHeisenberg R m) :=
  LieAlgebra.IsSolvable.mk (R := R) (derivedSeries_two_eq_bot R m)

/-- The second term of the lower central series of `OddHeisenberg R m` vanishes. -/
theorem lowerCentralSeries_two_eq_bot :
    LieModule.lowerCentralSeries R (OddHeisenberg R m) (OddHeisenberg R m) 2 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro u _ v hv
  obtain ⟨hvx, hvy⟩ := x_and_y_eq_zero_of_mem_derivedSeries_one hv
  ext <;> simp [hvx, hvy]

/-- `OddHeisenberg R m` is nilpotent (of class at most `2`). -/
instance instIsNilpotent : LieRing.IsNilpotent (OddHeisenberg R m) :=
  (LieModule.isNilpotent_iff R _ _).mpr ⟨2, lowerCentralSeries_two_eq_bot R m⟩

/-- The center of `OddHeisenberg R m` is spanned by `genZ R m`. -/
theorem center_toSubmodule_eq_span_genZ :
    (center R (OddHeisenberg R m)).toSubmodule = R ∙ genZ R m := by
  ext u
  rw [LieSubmodule.mem_toSubmodule, mem_center_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨u.z, by ext <;> simp [hx, hy]⟩, by rintro ⟨c, rfl⟩; simp⟩

/-- The center of `OddHeisenberg R m` is linearly isomorphic to `R`. -/
def centerEquiv : center R (OddHeisenberg R m) ≃ₗ[R] R where
  toFun u := u.1.z
  invFun r := ⟨r • genZ R m, (mem_center_iff _).mpr (by simp)⟩
  left_inv u := Subtype.ext <| by
    obtain ⟨hx, hy⟩ := (mem_center_iff u.1).mp u.2; ext <;> simp [hx, hy]
  right_inv r := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over any field `K`, the center of `OddHeisenberg K m` has dimension `1`. -/
theorem finrank_center (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (center K (OddHeisenberg K m)) = 1 := by
  rw [(centerEquiv K m).finrank_eq, Module.finrank_self]

/-- Explicit Lie algebra isomorphism between `OddHeisenberg R 1` and `TauCeti.heisenberg R`. -/
def lieEquivTauCetiHeisenberg : OddHeisenberg R 1 ≃ₗ⁅R⁆ TauCeti.heisenberg R where
  toFun u := u.x 0 • TauCeti.heisenbergX R + u.y 0 • TauCeti.heisenbergY R +
    u.z • TauCeti.heisenbergZ R
  invFun A := ⟨fun _ ↦ (A : Matrix (Fin 3) (Fin 3) R) 0 1,
    fun _ ↦ (A : Matrix (Fin 3) (Fin 3) R) 1 2, (A : Matrix (Fin 3) (Fin 3) R) 0 2⟩
  left_inv u := by
    ext i
    · rw [Fin.eq_zero i]; simp
    · rw [Fin.eq_zero i]; simp
    · simp
  right_inv A := (TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A).symm
  map_add' u v := by simp [add_smul]; abel
  map_smul' r u := by simp [smul_add, mul_smul]
  map_lie' {u v} := by
    rw [TauCeti.lie_eq_smul_heisenbergZ]
    simp [mul_comm (u.y 0) (v.x 0)]

theorem lieEquivTauCetiHeisenberg_def (u : OddHeisenberg R 1) :
    lieEquivTauCetiHeisenberg R u = u.x 0 • TauCeti.heisenbergX R +
      u.y 0 • TauCeti.heisenbergY R + u.z • TauCeti.heisenbergZ R := rfl
@[simp, grind =] theorem lieEquivTauCetiHeisenberg_apply (u : OddHeisenberg R 1) :
    lieEquivTauCetiHeisenberg R u = u.x 0 • TauCeti.heisenbergX R +
      u.y 0 • TauCeti.heisenbergY R + u.z • TauCeti.heisenbergZ R := rfl
@[simp, grind =] theorem lieEquivTauCetiHeisenberg_symm_apply (A : TauCeti.heisenberg R) :
    (lieEquivTauCetiHeisenberg R).symm A = ⟨fun _ ↦ (A : Matrix (Fin 3) (Fin 3) R) 0 1,
      fun _ ↦ (A : Matrix (Fin 3) (Fin 3) R) 1 2, (A : Matrix (Fin 3) (Fin 3) R) 0 2⟩ := rfl
theorem lieEquivTauCetiHeisenberg_genX :
    lieEquivTauCetiHeisenberg R (genX R 1 0) = TauCeti.heisenbergX R := by simp
theorem lieEquivTauCetiHeisenberg_genY :
    lieEquivTauCetiHeisenberg R (genY R 1 0) = TauCeti.heisenbergY R := by simp
theorem lieEquivTauCetiHeisenberg_genZ :
    lieEquivTauCetiHeisenberg R (genZ R 1) = TauCeti.heisenbergZ R := by simp

variable {R m}

/-- **Universal basis recognition for `OddHeisenberg R m`**: any `R`-Lie algebra `L` admitting a
`((Fin m ⊕ Fin m) ⊕ Unit)`-basis satisfying the canonical Heisenberg relations is isomorphic to
`OddHeisenberg R m`. -/
noncomputable def lieEquivOfBasis {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ((Fin m ⊕ Fin m) ⊕ Unit) R L)
    (hXY : ∀ i j : Fin m,
      ⁅b (Sum.inl (Sum.inl i)), b (Sum.inl (Sum.inr j))⁆ =
        if i = j then b (Sum.inr ()) else 0)
    (hXX : ∀ i j : Fin m, ⁅b (Sum.inl (Sum.inl i)), b (Sum.inl (Sum.inl j))⁆ = 0)
    (hYY : ∀ i j : Fin m, ⁅b (Sum.inl (Sum.inr i)), b (Sum.inl (Sum.inr j))⁆ = 0)
    (hZX : ∀ i : Fin m, ⁅b (Sum.inr ()), b (Sum.inl (Sum.inl i))⁆ = 0)
    (hZY : ∀ i : Fin m, ⁅b (Sum.inr ()), b (Sum.inl (Sum.inr i))⁆ = 0) :
    OddHeisenberg R m ≃ₗ⁅R⁆ L :=
  { (basis R m).equiv b (Equiv.refl _) with
    map_lie' {u v} :=
      have heZ : (basis R m).equiv b (Equiv.refl _) (genZ R m) = b (Sum.inr ()) := by
        rw [← basis_inr R m (), Module.Basis.equiv_apply, Equiv.refl_apply]
      basis_equiv_map_lie (basis R m) b (fun idx₁ idx₂ ↦ by
        rcases idx₁ with (i | i) | ⟨⟩ <;> rcases idx₂ with (j | j) | ⟨⟩
        · simp [hXX i j]
        · simp only [basis_inl_inl, basis_inl_inr, lie_genX_genY, hXY i j]
          by_cases hij : i = j
          · subst hij; simp [heZ]
          · simp [hij]
        · rw [basis_inl_inl, basis_inr, lie_genZ, map_zero,
            ← lie_skew (b (Sum.inl (Sum.inl i))) (b (Sum.inr ())), hZX i, neg_zero]
        · simp only [basis_inl_inr, basis_inl_inl, lie_genY_genX,
            ← lie_skew (b (Sum.inl (Sum.inr i))) (b (Sum.inl (Sum.inl j))), hXY j i]
          by_cases hij : i = j
          · subst hij; simp [heZ]
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
        · simp [hYY i j]
        · rw [basis_inl_inr, basis_inr, lie_genZ, map_zero,
            ← lie_skew (b (Sum.inl (Sum.inr i))) (b (Sum.inr ())), hZY i, neg_zero]
        · simp [hZX j]
        · simp [hZY j]
        · simp) u v }

theorem lieEquivOfBasis_def {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ((Fin m ⊕ Fin m) ⊕ Unit) R L) (hXY hXX hYY hZX hZY)
    (u : OddHeisenberg R m) :
    lieEquivOfBasis b hXY hXX hYY hZX hZY u = (basis R m).equiv b (Equiv.refl _) u := rfl

@[simp] theorem lieEquivOfBasis_genX {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ((Fin m ⊕ Fin m) ⊕ Unit) R L) (hXY hXX hYY hZX hZY) (i : Fin m) :
    lieEquivOfBasis b hXY hXX hYY hZX hZY (genX R m i) = b (Sum.inl (Sum.inl i)) := by
  rw [lieEquivOfBasis_def, ← basis_inl_inl R m i, Module.Basis.equiv_apply, Equiv.refl_apply]

@[simp] theorem lieEquivOfBasis_genY {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ((Fin m ⊕ Fin m) ⊕ Unit) R L) (hXY hXX hYY hZX hZY) (i : Fin m) :
    lieEquivOfBasis b hXY hXX hYY hZX hZY (genY R m i) = b (Sum.inl (Sum.inr i)) := by
  rw [lieEquivOfBasis_def, ← basis_inl_inr R m i, Module.Basis.equiv_apply, Equiv.refl_apply]

@[simp] theorem lieEquivOfBasis_genZ {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ((Fin m ⊕ Fin m) ⊕ Unit) R L) (hXY hXX hYY hZX hZY) :
    lieEquivOfBasis b hXY hXX hYY hZX hZY (genZ R m) = b (Sum.inr ()) := by
  rw [lieEquivOfBasis_def, ← basis_inr R m (), Module.Basis.equiv_apply, Equiv.refl_apply]

@[simp] theorem lieEquivOfBasis_symm_apply_basis {L : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ((Fin m ⊕ Fin m) ⊕ Unit) R L) (hXY hXX hYY hZX hZY)
    (idx : (Fin m ⊕ Fin m) ⊕ Unit) :
    (lieEquivOfBasis b hXY hXX hYY hZX hZY).symm (b idx) = basis R m idx := by
  apply EquivLike.injective (lieEquivOfBasis b hXY hXX hYY hZX hZY)
  rw [LieEquiv.apply_symm_apply, lieEquivOfBasis_def, Module.Basis.equiv_apply, Equiv.refl_apply]

end LieStructure

end OddHeisenberg

/-- Two odd-dimensional Heisenberg Lie algebras `OddHeisenberg K m` and `OddHeisenberg K m'` over a
field `K` are isomorphic as `K`-Lie algebras if and only if `m = m'`. -/
theorem nonempty_oddHeisenberg_lieEquiv_iff (K : Type*) [Field K] (m m' : ℕ) :
    Nonempty (OddHeisenberg K m ≃ₗ⁅K⁆ OddHeisenberg K m') ↔ m = m' := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨LieEquiv.refl⟩⟩
  have hdim := e.toLinearEquiv.finrank_eq
  rw [OddHeisenberg.finrank_eq, OddHeisenberg.finrank_eq] at hdim
  omega

end Papers.arxiv_2108_08159
