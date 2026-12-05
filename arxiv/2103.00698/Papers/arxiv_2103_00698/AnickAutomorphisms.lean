module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Kuroda, Tran Giang Nam, "Anick type
   automorphisms and new irreducible representations of Leavitt path algebras",
   arXiv:2103.00698v1, https://arxiv.org/abs/2103.00698v1, DOI: https://doi.org/10.4171/jncg/489.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00698.MatrixEndomorphisms

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Unital Matrix Automorphisms, Anick Automorphisms, and Rose Equivalence (Section 2)

Formalization of `main.tex:261-350` of Kuroda and Nam (`arXiv:2103.00698`):

* **Corollary 2.3 (`\label{Anicktype1}`)**: `unitMatrixEndomorphism` ($\phi_P$),
  `existsUnique_unitMatrixEndomorphism`, `unitMatrixAutomorphism`, and
  `unitMatrixAutomorphism_symm` ($\phi_P^{-1} = \phi_{P^{-1}}$) for `[Finite V]`.
* **Examples 2.4 (`main.tex:279-283`)**: `roseOneGhostMatrixUnit` ($P = (e^*)$ on $R_1$),
  `roseOneExampleEndo`, `not_bijective_roseOneExampleEndo`, and `roseOneExampleEndo_entry_ne`,
  showing entrywise invariance in Corollary 2.3(ii) cannot be removed.
* **Corollary 2.5 (`\label{Anicktype2}`)**: `anickAutomorphism` ($\sigma_p$),
  `anickAutomorphism_symm` ($\sigma_p^{-1} = \sigma_{-p}$), `anickAutomorphism_eq_self_of_mem`,
  and `existsUnique_anickAutomorphism` on $L_K(V)$.
* **Proposition 2.6 (`\label{LA}`)**: `leavittAlgebraOneNAlgEquivOfPos` and
  `leavittAlgebraOneNAlgEquiv` ($L_K(1, n) \cong L_K(R_n)$).
* **Corollary 2.8 (`\label{Anicktype3}`)**: `anickRoseAutomorphism`, `anickRoseAutomorphism_symm`,
  `anickRoseAutomorphism_zero`, and `existsUnique_anickRoseAutomorphism` on $L_K(R_n)$ ($n \ge 2$).
-/

public section

universe u v w

namespace Papers.arxiv_2103_00698

open Quiver Quiver.RowFiniteLeavittPathAlgebra

/-! ### 1. Corollary 2.3: Unital matrix endomorphisms and automorphisms -/

section CorollaryTwoThree

variable {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V] [Finite V] {n : ℕ} {v w : V}

/-- Commutation of the inverse matrix $P^{-1}$ with `vertexDiag K n w` when $P$ is a unit
commuting with `vertexDiag K n w` (`main.tex` line 274). -/
theorem vertexDiag_mul_inv_eq_inv_mul_vertexDiag
    (P : (Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))ˣ)
    (hwP : vertexDiag K n w * P.val = P.val * vertexDiag K n w) :
    vertexDiag K n w * (↑P⁻¹ : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)) =
      (↑P⁻¹ : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)) * vertexDiag K n w := by
  let W := vertexDiag K n w
  let Q : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V) := ↑P⁻¹
  calc W * Q = (Q * P.val) * (W * Q) := by rw [P.inv_mul, one_mul]
    _ = Q * ((P.val * W) * Q) := by simp only [Matrix.mul_assoc]
    _ = Q * ((W * P.val) * Q) := by rw [← hwP]
    _ = Q * W := by rw [Matrix.mul_assoc W, P.mul_inv, mul_one]

private theorem matrixEndomorphism_unit_map_one (e : Fin n → (v ⟶ w)) (he : Function.Injective e)
    (P : (Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))ˣ)
    (hwP : vertexDiag K n w * P.val = P.val * vertexDiag K n w) :
    matrixEndomorphism e he P.val (↑P⁻¹) hwP (vertexDiag_mul_inv_eq_inv_mul_vertexDiag P hwP)
      (by rw [P.mul_inv, Matrix.mul_one]) (by rw [P.inv_mul, Matrix.mul_one]) 1 = 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  simp only [one_eq_sum_vertex, map_sum, matrixEndomorphism_vertex]

/-- **Corollary 2.3(i)** (`main.tex` `\label{Anicktype1}`): the unital $K$-algebra endomorphism
$\phi_P : L_K(V) \to L_K(V)$ associated with a unit $P \in (M_n(L_K(V)))^\times$ satisfying
$w P = P w$. -/
noncomputable def unitMatrixEndomorphism (e : Fin n → (v ⟶ w)) (he : Function.Injective e)
    (P : (Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))ˣ)
    (hwP : vertexDiag K n w * P.val = P.val * vertexDiag K n w) :
    RowFiniteLeavittPathAlgebra K V →ₐ[K] RowFiniteLeavittPathAlgebra K V :=
  upgradeToAlgHom
    (matrixEndomorphism e he P.val (↑P⁻¹) hwP (vertexDiag_mul_inv_eq_inv_mul_vertexDiag P hwP)
      (by rw [P.mul_inv, Matrix.mul_one]) (by rw [P.inv_mul, Matrix.mul_one]))
    (matrixEndomorphism_unit_map_one e he P hwP)

section UnitEndoAPI

variable (e : Fin n → (v ⟶ w)) (he : Function.Injective e)
variable (P : (Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))ˣ)
variable (hwP : vertexDiag K n w * P.val = P.val * vertexDiag K n w)

private theorem unitMatrixEndomorphism_eq (x : RowFiniteLeavittPathAlgebra K V) :
    unitMatrixEndomorphism e he P hwP x =
      matrixEndomorphism e he P.val (↑P⁻¹) hwP (vertexDiag_mul_inv_eq_inv_mul_vertexDiag P hwP)
        (by rw [P.mul_inv, Matrix.mul_one]) (by rw [P.inv_mul, Matrix.mul_one]) x :=
  upgradeToAlgHom_apply ..

@[simp, grind =]
theorem unitMatrixEndomorphism_vertex (u : V) :
    unitMatrixEndomorphism e he P hwP (vertex u) = vertex u := by
  simp [unitMatrixEndomorphism]

theorem unitMatrixEndomorphism_arrow_apply (i : Fin n) :
    unitMatrixEndomorphism e he P hwP (arrow (e i)) = ∑ k : Fin n, arrow (e k) * P.val k i := by
  rw [unitMatrixEndomorphism, upgradeToAlgHom_apply, matrixEndomorphism_arrow_apply]

theorem unitMatrixEndomorphism_ghost_apply (i : Fin n) :
    unitMatrixEndomorphism e he P hwP (ghost (e i)) =
      ∑ k : Fin n, (↑P⁻¹ : Matrix (Fin n) (Fin n) _) i k * ghost (e k) := by
  rw [unitMatrixEndomorphism, upgradeToAlgHom_apply, matrixEndomorphism_ghost_apply]

@[simp]
theorem unitMatrixEndomorphism_arrow_of_ne {a b : V} (f : a ⟶ b)
    (hf : ∀ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩) :
    unitMatrixEndomorphism e he P hwP (arrow f) = arrow f := by
  simp [unitMatrixEndomorphism, hf]

@[simp]
theorem unitMatrixEndomorphism_ghost_of_ne {a b : V} (f : a ⟶ b)
    (hf : ∀ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩) :
    unitMatrixEndomorphism e he P hwP (ghost f) = ghost f := by
  simp [unitMatrixEndomorphism, hf]

end UnitEndoAPI

/-- **Corollary 2.3(i) uniqueness** (`main.tex` `\label{Anicktype1}`): existence and uniqueness
of the unital $K$-algebra endomorphism $\phi_P : L_K(V) \to L_K(V)$. -/
theorem existsUnique_unitMatrixEndomorphism (e : Fin n → (v ⟶ w)) (he : Function.Injective e)
    (P : (Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))ˣ)
    (hwP : vertexDiag K n w * P.val = P.val * vertexDiag K n w) :
    ∃! φ : RowFiniteLeavittPathAlgebra K V →ₐ[K] RowFiniteLeavittPathAlgebra K V,
      (∀ u : V, φ (vertex u) = vertex u) ∧
      (∀ ⦃a b : V⦄ (f : a ⟶ b),
        (∀ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩) →
        φ (arrow f) = arrow f ∧ φ (ghost f) = ghost f) ∧
      (∀ i : Fin n, φ (arrow (e i)) = ∑ k : Fin n, arrow (e k) * P.val k i) ∧
      (∀ i : Fin n,
        φ (ghost (e i)) = ∑ k : Fin n, (↑P⁻¹ : Matrix (Fin n) (Fin n) _) i k * ghost (e k)) := by
  let φ := unitMatrixEndomorphism e he P hwP
  have hspec : (∀ u : V, φ (vertex u) = vertex u) ∧ (∀ ⦃a b : V⦄ (f : a ⟶ b),
        (∀ i : Fin n, (⟨a, b, f⟩ : Quiver.Total V) ≠ ⟨v, w, e i⟩) →
        φ (arrow f) = arrow f ∧ φ (ghost f) = ghost f) ∧
      (∀ i : Fin n, φ (arrow (e i)) = ∑ k : Fin n, arrow (e k) * P.val k i) ∧
      (∀ i : Fin n,
        φ (ghost (e i)) = ∑ k : Fin n, (↑P⁻¹ : Matrix (Fin n) (Fin n) _) i k * ghost (e k)) :=
    ⟨fun _ ↦ unitMatrixEndomorphism_vertex .., fun _ _ _ hf ↦
        ⟨unitMatrixEndomorphism_arrow_of_ne (hf := hf) ..,
         unitMatrixEndomorphism_ghost_of_ne (hf := hf) ..⟩,
      fun _ ↦ unitMatrixEndomorphism_arrow_apply ..,
      fun _ ↦ unitMatrixEndomorphism_ghost_apply ..⟩
  refine ⟨φ, hspec, fun ψ hψ ↦ DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun
    ((existsUnique_matrixEndomorphism e he P.val (↑P⁻¹) hwP
      (vertexDiag_mul_inv_eq_inv_mul_vertexDiag P hwP) (by rw [P.mul_inv, Matrix.mul_one])
      (by rw [P.inv_mul, Matrix.mul_one])).unique (y₁ := ψ.toNonUnitalAlgHom)
      (y₂ := φ.toNonUnitalAlgHom) hψ hspec) x⟩

end CorollaryTwoThree

section CorollaryTwoThreeAuto

variable {K : Type w} [Field K] {V : Type u} [Quiver.{v} V] [Finite V] {n : ℕ} {v w : V}
variable (e : Fin n → (v ⟶ w)) (he : Function.Injective e)
variable (P : (Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))ˣ)
variable (hwP : vertexDiag K n w * P.val = P.val * vertexDiag K n w)

private theorem unitMatrix_hfix_to_nonUnital
    (hfix : ∀ i j : Fin n, unitMatrixEndomorphism e he P hwP (P.val i j) = P.val i j) :
    MatrixEntriesFix e he P.val (↑P⁻¹) hwP (vertexDiag_mul_inv_eq_inv_mul_vertexDiag P hwP)
      (by rw [P.mul_inv, Matrix.mul_one]) (by rw [P.inv_mul, Matrix.mul_one]) :=
  Or.inl fun i j ↦ by rw [← unitMatrixEndomorphism_eq e he P hwP (P.val i j), hfix i j]

/-- **Corollary 2.3(ii)** (`main.tex` `\label{Anicktype1}`): when $K$ is a field and
$\phi_P(p_{i, j}) = p_{i, j}$ for all $i, j$, $\phi_P$ is a unital $K$-algebra automorphism of
$L_K(V)$ with inverse $\phi_{P^{-1}}$. -/
noncomputable def unitMatrixAutomorphism
    (hfix : ∀ i j : Fin n, unitMatrixEndomorphism e he P hwP (P.val i j) = P.val i j) :
    RowFiniteLeavittPathAlgebra K V ≃ₐ[K] RowFiniteLeavittPathAlgebra K V :=
  upgradeToAlgEquiv
    (matrixAutomorphism e he P.val (↑P⁻¹) hwP (vertexDiag_mul_inv_eq_inv_mul_vertexDiag P hwP)
      (by rw [P.mul_inv, Matrix.mul_one]) (by rw [P.inv_mul, Matrix.mul_one])
      (unitMatrix_hfix_to_nonUnital e he P hwP hfix))
    (by rw [matrixAutomorphism_apply]; exact matrixEndomorphism_unit_map_one e he P hwP)

@[simp, grind =]
theorem unitMatrixAutomorphism_apply
    (hfix : ∀ i j : Fin n, unitMatrixEndomorphism e he P hwP (P.val i j) = P.val i j)
    (x : RowFiniteLeavittPathAlgebra K V) :
    unitMatrixAutomorphism e he P hwP hfix x = unitMatrixEndomorphism e he P hwP x := by
  rw [unitMatrixAutomorphism, upgradeToAlgEquiv_apply, matrixAutomorphism_apply,
    unitMatrixEndomorphism_eq]

/-- Entrywise invariance of $P^{-1}$ under $\phi_{P^{-1}}$ whenever $\phi_P$ fixes all entries of
$P$ (`main.tex` line 274). -/
theorem unitMatrixEndomorphism_inv_fixes_inv
    (hfix : ∀ i j : Fin n, unitMatrixEndomorphism e he P hwP (P.val i j) = P.val i j) :
    ∀ i j : Fin n,
      unitMatrixEndomorphism e he P⁻¹ (vertexDiag_mul_inv_eq_inv_mul_vertexDiag P hwP)
        ((↑P⁻¹ : Matrix (Fin n) (Fin n) _) i j) =
        (↑P⁻¹ : Matrix (Fin n) (Fin n) _) i j := by
  let ψ := unitMatrixEndomorphism e he P⁻¹ (vertexDiag_mul_inv_eq_inv_mul_vertexDiag P hwP)
  have hcomp : ∀ x : RowFiniteLeavittPathAlgebra K V,
      ψ (unitMatrixEndomorphism e he P hwP x) = x := fun x ↦ by
    have hsw := matrixEndomorphism_swap_comp_eq_id e he P.val (↑P⁻¹) hwP
      (vertexDiag_mul_inv_eq_inv_mul_vertexDiag P hwP) (by rw [P.mul_inv, Matrix.mul_one])
      (by rw [P.inv_mul, Matrix.mul_one]) (unitMatrix_hfix_to_nonUnital e he P hwP hfix)
    rw [unitMatrixEndomorphism_eq e he P hwP x, unitMatrixEndomorphism_eq e he P⁻¹ _ _]
    simpa [inv_inv] using DFunLike.congr_fun hsw x
  have hP' : P.val.map ψ = P.val := Matrix.ext fun i j ↦ by
    calc ψ (P.val i j) = ψ (unitMatrixEndomorphism e he P hwP (P.val i j)) := by rw [hfix i j]
      _ = P.val i j := hcomp (P.val i j)
  let Q' := ((↑P⁻¹ : Matrix (Fin n) (Fin n) _)).map ψ
  have hPQ' : P.val * Q' = 1 := by
    have hmul : (P.val * (↑P⁻¹ : Matrix (Fin n) (Fin n) _)).map ψ =
        (1 : Matrix (Fin n) (Fin n) _) := by
      rw [P.mul_inv]; ext i j; rw [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    have hmap : (P.val * (↑P⁻¹ : Matrix (Fin n) (Fin n) _)).map ψ = P.val.map ψ * Q' := by
      ext i j; rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [Q']; rw [Matrix.map_apply, Matrix.map_apply, map_mul]
    rwa [hmap, hP'] at hmul
  have hQ' : Q' = ↑P⁻¹ := calc
    Q' = (↑P⁻¹ * P.val) * Q' := by rw [P.inv_mul, Matrix.one_mul]
    _ = ↑P⁻¹ := by rw [Matrix.mul_assoc, hPQ', Matrix.mul_one]
  intro i j; exact congrFun (congrFun hQ' i) j

/-- **Corollary 2.3(ii) inverse formula** (`main.tex` line 272): `ϕ_P⁻¹ = ϕ_{P⁻¹}`. -/
@[simp]
theorem unitMatrixAutomorphism_symm
    (hfix : ∀ i j : Fin n, unitMatrixEndomorphism e he P hwP (P.val i j) = P.val i j) :
    (unitMatrixAutomorphism e he P hwP hfix).symm =
      unitMatrixAutomorphism e he P⁻¹ (vertexDiag_mul_inv_eq_inv_mul_vertexDiag P hwP)
        (unitMatrixEndomorphism_inv_fixes_inv e he P hwP hfix) := by
  ext x; rw [unitMatrixAutomorphism, upgradeToAlgEquiv_symm_apply, matrixAutomorphism_symm,
    matrixAutomorphism_apply, unitMatrixAutomorphism_apply, unitMatrixEndomorphism_eq]; congr 1

end CorollaryTwoThreeAuto

/-! ### 2. Examples 2.4: Non-bijective counterexample on `WeightedRoseQuiver 1` -/

section ExampleTwoFour

variable (K : Type w) [CommRing K]

/-- The $1 \times 1$ unit matrix $P = (e^*)$ over $L_K(R_1)$ with inverse $(e)$
(`main.tex` lines 279–283). -/
noncomputable def roseOneGhostMatrixUnit :
    (Matrix (Fin 1) (Fin 1) (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 1)))ˣ where
  val := fun _ _ ↦ ghost (k := K) (rosePetal (0 : Fin 1))
  inv := fun _ _ ↦ arrow (k := K) (rosePetal (0 : Fin 1))
  val_inv := by
    ext i j; fin_cases i; fin_cases j
    change ∑ _ : Fin 1, ghost (k := K) (rosePetal (0 : Fin 1)) * arrow (rosePetal (0 : Fin 1)) =
      (1 : Matrix (Fin 1) (Fin 1) (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 1))) 0 0
    rw [Fin.sum_univ_one, ghost_mul_arrow_rosePetal_self, Matrix.one_apply_eq]
  inv_val := by
    ext i j; fin_cases i; fin_cases j
    change ∑ _ : Fin 1, arrow (k := K) (rosePetal (0 : Fin 1)) * ghost (rosePetal (0 : Fin 1)) =
      (1 : Matrix (Fin 1) (Fin 1) (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 1))) 0 0
    have hsum := sum_arrow_mul_ghost_rosePetal K (n := 1) Nat.zero_lt_one
    rw [Fin.sum_univ_one] at hsum; rw [Fin.sum_univ_one, Matrix.one_apply_eq]; exact hsum

private theorem vertexDiag_roseOne_comm :
    vertexDiag K 1 (@WeightedRoseQuiver.base 1) * (roseOneGhostMatrixUnit K).val =
      (roseOneGhostMatrixUnit K).val * vertexDiag K 1 (@WeightedRoseQuiver.base 1) := by
  rw [vertexDiag_mul_eq_mul_vertexDiag_iff]; intro i j; fin_cases i; fin_cases j
  change vertex (k := K) (@WeightedRoseQuiver.base 1) * ghost (rosePetal (0 : Fin 1)) =
    ghost (rosePetal (0 : Fin 1)) * vertex .base
  rw [vertex_mul_ghost, ghost_mul_vertex]

/-- The endomorphism $\phi_P$ of $L_K(R_1)$ for $P = (e^*)$ (`main.tex` lines 280–283). -/
noncomputable def roseOneExampleEndo :
    RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 1) →ₐ[K]
      RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 1) :=
  unitMatrixEndomorphism (rosePetal (n := 1)) rosePetal_injective
    (roseOneGhostMatrixUnit K) (vertexDiag_roseOne_comm K)

@[simp]
theorem roseOneExampleEndo_arrow :
    roseOneExampleEndo K (arrow (rosePetal (0 : Fin 1))) = 1 := by
  rw [roseOneExampleEndo, unitMatrixEndomorphism_arrow_apply, Fin.sum_univ_one]
  have hsum := sum_arrow_mul_ghost_rosePetal K (n := 1) Nat.zero_lt_one
  rwa [Fin.sum_univ_one] at hsum

@[simp]
theorem roseOneExampleEndo_ghost :
    roseOneExampleEndo K (ghost (rosePetal (0 : Fin 1))) = 1 := by
  rw [roseOneExampleEndo, unitMatrixEndomorphism_ghost_apply, Fin.sum_univ_one]
  have hsum := sum_arrow_mul_ghost_rosePetal K (n := 1) Nat.zero_lt_one
  rwa [Fin.sum_univ_one] at hsum

private theorem laurent_T_ne_one [Nontrivial K] {m : ℤ} (hm : m ≠ 0) :
    (LaurentPolynomial.T m : LaurentPolynomial K) ≠ 1 := fun h ↦ by
  have hc := congrArg (fun f : LaurentPolynomial K ↦ f.coeff m) h
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply,
    ite_eq_left rfl, ite_eq_right hm.symm] at hc; exact one_ne_zero hc

/-- **Examples 2.4** (`main.tex` lines 280–283): over any nontrivial ring $K$, $\phi_{(e^*)}$ on
$L_K(R_1)$ is not bijective (`φ(e) = φ(1) = 1` while `e ≠ 1`) and fails to fix the matrix entry
`e^*` (`φ(e^*) = 1 ≠ e^*`). -/
theorem not_bijective_roseOneExampleEndo [Nontrivial K] :
    ¬ Function.Bijective (roseOneExampleEndo K) := fun hbij ↦ by
  have heq : arrow (k := K) (rosePetal (0 : Fin 1)) = 1 :=
    hbij.injective (by rw [roseOneExampleEndo_arrow, map_one])
  have hL := congrArg (weightedRoseOneAlgEquiv K) heq
  have har : rosePetal (0 : Fin 1) = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [har, weightedRoseOneAlgEquiv_arrow, map_one] at hL; exact laurent_T_ne_one K one_ne_zero hL

/-- In Examples 2.4, $\phi_P(e^*) = 1 \neq e^*$, showing that the entrywise invariance assumption
in Corollary 2.3(ii) cannot be omitted. -/
theorem roseOneExampleEndo_entry_ne [Nontrivial K] :
    roseOneExampleEndo K ((roseOneGhostMatrixUnit K).val 0 0) ≠
      (roseOneGhostMatrixUnit K).val 0 0 := by
  change roseOneExampleEndo K (ghost (rosePetal (0 : Fin 1))) ≠ ghost (rosePetal (0 : Fin 1))
  rw [roseOneExampleEndo_ghost]; intro h
  have hL := congrArg (weightedRoseOneAlgEquiv K) h.symm
  have har : rosePetal (0 : Fin 1) = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [har, weightedRoseOneAlgEquiv_ghost, map_one] at hL; exact laurent_T_ne_one K (by decide) hL

end ExampleTwoFour

/-! ### 3. Corollary 2.5: Anick-type automorphisms $\sigma_p$ on unital Leavitt path algebras -/

section CorollaryTwoFive

variable {K : Type w} [Field K] {V : Type u} [Quiver.{v} V] {v w : V}

private def twoEdgePair (e₁ e₂ : v ⟶ w) : Fin 2 → (v ⟶ w)
  | ⟨0, _⟩ => e₁
  | ⟨1, _⟩ => e₂

private theorem twoEdgePair_injective {e₁ e₂ : v ⟶ w} (hne : e₁ ≠ e₂) :
    Function.Injective (twoEdgePair e₁ e₂) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hne hij) |
    exact False.elim (hne hij.symm)

variable [Finite V]

private noncomputable def upperTriangularUnit (p : RowFiniteLeavittPathAlgebra K V) :
    (Matrix (Fin 2) (Fin 2) (RowFiniteLeavittPathAlgebra K V))ˣ where
  val := Matrix.of ![![1, p], ![0, 1]]
  inv := Matrix.of ![![1, -p], ![0, 1]]
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

private theorem upperTriangularUnit_comm_vertexDiag {p : RowFiniteLeavittPathAlgebra K V}
    (hwp : vertex (k := K) w * p = p * vertex w) :
    vertexDiag K 2 w * (upperTriangularUnit p).val =
      (upperTriangularUnit p).val * vertexDiag K 2 w := by
  rw [vertexDiag_mul_eq_mul_vertexDiag_iff]
  intro i j; fin_cases i <;> fin_cases j <;> simp [upperTriangularUnit, hwp]

private theorem unitMatrixEndomorphism_upperTriangular_eq_self_of_mem
    {e₁ e₂ : v ⟶ w} (hne : e₁ ≠ e₂) {p : RowFiniteLeavittPathAlgebra K V}
    (hwp : vertex (k := K) w * p = p * vertex w) :
    ∀ {q : RowFiniteLeavittPathAlgebra K V}, q ∈ anickSubalgebra K e₁ e₂ →
      unitMatrixEndomorphism (twoEdgePair e₁ e₂) (twoEdgePair_injective hne)
        (upperTriangularUnit p) (upperTriangularUnit_comm_vertexDiag hwp) q = q := by
  let φ := unitMatrixEndomorphism (twoEdgePair e₁ e₂) (twoEdgePair_injective hne)
    (upperTriangularUnit p) (upperTriangularUnit_comm_vertexDiag hwp)
  have hle : anickSubalgebra K e₁ e₂ ≤ AlgHom.equalizer φ (AlgHom.id K _) := by
    rw [anickSubalgebra_le_iff]
    refine ⟨fun u ↦ unitMatrixEndomorphism_vertex _ _ _ _ u, fun a b f hf ↦ ?_,
      fun a b f hf ↦ ?_⟩
    · change φ (arrow f) = arrow f
      by_cases h0 : (⟨a, b, f⟩ : Quiver.Total V) = ⟨v, w, e₁⟩
      · rcases (by simpa [Quiver.Total.ext_iff] using h0 : a = v ∧ b = w ∧ HEq f e₁) with
          ⟨rfl, rfl, hf0⟩
        obtain rfl := eq_of_heq hf0; change φ (arrow (twoEdgePair f e₂ 0)) = arrow f
        rw [unitMatrixEndomorphism_arrow_apply, Fin.sum_univ_two]
        simp [twoEdgePair, upperTriangularUnit]
      · exact unitMatrixEndomorphism_arrow_of_ne _ _ _ _ f fun i ↦ by fin_cases i; exacts [h0, hf]
    · change φ (ghost f) = ghost f
      by_cases h1 : (⟨a, b, f⟩ : Quiver.Total V) = ⟨v, w, e₂⟩
      · rcases (by simpa [Quiver.Total.ext_iff] using h1 : a = v ∧ b = w ∧ HEq f e₂) with
          ⟨rfl, rfl, hf1⟩
        obtain rfl := eq_of_heq hf1; change φ (ghost (twoEdgePair e₁ f 1)) = ghost f
        rw [unitMatrixEndomorphism_ghost_apply, Fin.sum_univ_two]
        change ((upperTriangularUnit p)⁻¹ : (Matrix (Fin 2) (Fin 2) _)ˣ).val 1 0 * ghost e₁ +
          ((upperTriangularUnit p)⁻¹ : (Matrix (Fin 2) (Fin 2) _)ˣ).val 1 1 * ghost f = ghost f
        change (0 : RowFiniteLeavittPathAlgebra K V) * ghost e₁ + 1 * ghost f = ghost f; simp
      · exact unitMatrixEndomorphism_ghost_of_ne _ _ _ _ f fun i ↦ by fin_cases i; exacts [hf, h1]
  intro q hq; exact hle hq

private theorem unitMatrixEndomorphism_upperTriangular_fixes_entries
    {e₁ e₂ : v ⟶ w} (hne : e₁ ≠ e₂) {p : RowFiniteLeavittPathAlgebra K V}
    (hp : p ∈ anickSubalgebra K e₁ e₂) (hwp : vertex (k := K) w * p = p * vertex w) :
    ∀ i j : Fin 2,
      unitMatrixEndomorphism (twoEdgePair e₁ e₂) (twoEdgePair_injective hne)
        (upperTriangularUnit p) (upperTriangularUnit_comm_vertexDiag hwp)
        ((upperTriangularUnit p).val i j) = (upperTriangularUnit p).val i j := fun i j ↦ by
  fin_cases i <;> fin_cases j
  exacts [map_one _, unitMatrixEndomorphism_upperTriangular_eq_self_of_mem hne hwp hp,
    map_zero _, map_one _]

private theorem neg_comm_vertex {p : RowFiniteLeavittPathAlgebra K V}
    (hwp : vertex (k := K) w * p = p * vertex w) :
    vertex (k := K) w * (-p) = (-p) * vertex w := by rw [mul_neg, neg_mul, hwp]

section AnickAutoAPI

variable {e₁ e₂ : v ⟶ w} (hne : e₁ ≠ e₂) {p : RowFiniteLeavittPathAlgebra K V}
variable (hp : p ∈ anickSubalgebra K e₁ e₂) (hwp : vertex (k := K) w * p = p * vertex w)

/-- **Corollary 2.5** (`\label{Anicktype2}`, `main.tex` lines 287–305): over a field $K$ and
finite-vertex quiver $V$, for distinct parallel edges $e_1 \neq e_2 : v \to w$ and any
$p \in A_E(e_1, e_2)$ with $w p = p w$, construct the Anick-type automorphism $\sigma_p$ of
$L_K(V)$. -/
noncomputable def anickAutomorphism :
    RowFiniteLeavittPathAlgebra K V ≃ₐ[K] RowFiniteLeavittPathAlgebra K V :=
  unitMatrixAutomorphism (twoEdgePair e₁ e₂) (twoEdgePair_injective hne)
    (upperTriangularUnit p) (upperTriangularUnit_comm_vertexDiag hwp)
    (unitMatrixEndomorphism_upperTriangular_fixes_entries hne hp hwp)

@[simp]
theorem anickAutomorphism_vertex (u : V) :
    anickAutomorphism hne hp hwp (vertex u) = vertex u := by simp [anickAutomorphism]

@[simp]
theorem anickAutomorphism_arrow_first : anickAutomorphism hne hp hwp (arrow e₁) = arrow e₁ :=
  (unitMatrixAutomorphism_apply ..).trans
    (unitMatrixEndomorphism_upperTriangular_eq_self_of_mem hne hwp
      (arrow_first_mem_anickSubalgebra hne))

@[simp]
theorem anickAutomorphism_arrow_second :
    anickAutomorphism hne hp hwp (arrow e₂) = arrow e₂ + arrow e₁ * p := by
  rw [anickAutomorphism, unitMatrixAutomorphism_apply]
  have happ := unitMatrixEndomorphism_arrow_apply (twoEdgePair e₁ e₂)
    (twoEdgePair_injective hne) (upperTriangularUnit p) (upperTriangularUnit_comm_vertexDiag hwp) 1
  rw [Fin.sum_univ_two] at happ; change _ = arrow e₁ * p + arrow e₂ * 1 at happ
  exact happ.trans (by rw [mul_one, add_comm])

@[simp]
theorem anickAutomorphism_ghost_first :
    anickAutomorphism hne hp hwp (ghost e₁) = ghost e₁ - p * ghost e₂ := by
  rw [anickAutomorphism, unitMatrixAutomorphism_apply]
  have happ := unitMatrixEndomorphism_ghost_apply (twoEdgePair e₁ e₂)
    (twoEdgePair_injective hne) (upperTriangularUnit p) (upperTriangularUnit_comm_vertexDiag hwp) 0
  rw [Fin.sum_univ_two] at happ; change _ = 1 * ghost e₁ + (-p) * ghost e₂ at happ
  exact happ.trans (by rw [one_mul, neg_mul, sub_eq_add_neg])

@[simp]
theorem anickAutomorphism_ghost_second : anickAutomorphism hne hp hwp (ghost e₂) = ghost e₂ :=
  (unitMatrixAutomorphism_apply ..).trans
    (unitMatrixEndomorphism_upperTriangular_eq_self_of_mem hne hwp
      (ghost_second_mem_anickSubalgebra hne))

/-- Every element of $A_E(e_1, e_2)$ is fixed by $\sigma_p$ (`main.tex` line 295). -/
theorem anickAutomorphism_eq_self_of_mem {q : RowFiniteLeavittPathAlgebra K V}
    (hq : q ∈ anickSubalgebra K e₁ e₂) : anickAutomorphism hne hp hwp q = q :=
  (unitMatrixAutomorphism_apply ..).trans
    (unitMatrixEndomorphism_upperTriangular_eq_self_of_mem hne hwp hq)

/-- Inverse identification $\sigma_p^{-1} = \sigma_{-p}$ (`main.tex` line 293). -/
@[simp]
theorem anickAutomorphism_symm :
    (anickAutomorphism hne hp hwp).symm =
      anickAutomorphism hne (Subalgebra.neg_mem _ hp)
        (by rw [mul_neg, neg_mul, hwp]) := by
  apply AlgEquiv.ext; intro x
  apply (anickAutomorphism hne hp hwp).injective; rw [AlgEquiv.apply_symm_apply]
  let σ := anickAutomorphism hne hp hwp
  let τ := anickAutomorphism hne (Subalgebra.neg_mem _ hp) (neg_comm_vertex hwp)
  change x = σ (τ x)
  have hcomp : σ.toAlgHom.comp τ.toAlgHom = AlgHom.id K _ := by
    apply RowFiniteLeavittPathAlgebra.algHom_ext
    · intro u; simp [σ, τ]
    · intro a b f
      by_cases h2 : (⟨a, b, f⟩ : Quiver.Total V) = ⟨v, w, e₂⟩
      · rcases (by simpa [Quiver.Total.ext_iff] using h2 : a = v ∧ b = w ∧ HEq f e₂) with
          ⟨rfl, rfl, hf2⟩
        obtain rfl := eq_of_heq hf2; change σ (τ (arrow f)) = arrow f
        rw [anickAutomorphism_arrow_second, map_add, map_mul, anickAutomorphism_arrow_second,
          anickAutomorphism_arrow_first, map_neg, anickAutomorphism_eq_self_of_mem hne hp hwp hp,
          mul_neg]; abel
      · have hm := arrow_mem_anickSubalgebra (K := K) e₁ e₂ f h2; change σ (τ (arrow f)) = arrow f
        rw [anickAutomorphism_eq_self_of_mem hne _ _ hm,
          anickAutomorphism_eq_self_of_mem hne hp hwp hm]
    · intro a b f
      by_cases h1 : (⟨a, b, f⟩ : Quiver.Total V) = ⟨v, w, e₁⟩
      · rcases (by simpa [Quiver.Total.ext_iff] using h1 : a = v ∧ b = w ∧ HEq f e₁) with
          ⟨rfl, rfl, hf1⟩
        obtain rfl := eq_of_heq hf1; change σ (τ (ghost f)) = ghost f
        rw [anickAutomorphism_ghost_first, map_sub, map_mul, anickAutomorphism_ghost_first,
          anickAutomorphism_ghost_second, map_neg, anickAutomorphism_eq_self_of_mem hne hp hwp hp,
          neg_mul]; abel
      · have hm := ghost_mem_anickSubalgebra (K := K) e₁ e₂ f h1; change σ (τ (ghost f)) = ghost f
        rw [anickAutomorphism_eq_self_of_mem hne _ _ hm,
          anickAutomorphism_eq_self_of_mem hne hp hwp hm]
  exact (DFunLike.congr_fun hcomp x).symm

theorem anickAutomorphism_symm_arrow_second :
    (anickAutomorphism hne hp hwp).symm (arrow e₂) = arrow e₂ - arrow e₁ * p := by
  rw [anickAutomorphism_symm, anickAutomorphism_arrow_second, mul_neg, sub_eq_add_neg]

theorem anickAutomorphism_symm_ghost_first :
    (anickAutomorphism hne hp hwp).symm (ghost e₁) = ghost e₁ + p * ghost e₂ := by
  rw [anickAutomorphism_symm, anickAutomorphism_ghost_first, neg_mul, sub_neg_eq_add]

/-- Every element of $A_E(e_1, e_2)$ is fixed by $\sigma_p^{-1}$ (`main.tex` line 295). -/
theorem anickAutomorphism_symm_eq_self_of_mem {q : RowFiniteLeavittPathAlgebra K V}
    (hq : q ∈ anickSubalgebra K e₁ e₂) : (anickAutomorphism hne hp hwp).symm q = q := by
  rw [anickAutomorphism_symm]
  exact anickAutomorphism_eq_self_of_mem hne (Subalgebra.neg_mem _ hp) _ hq

end AnickAutoAPI

/-- **Corollary 2.5 uniqueness** (`main.tex` `\label{Anicktype2}`, lines 289–295): $\sigma_p$ is
the unique $K$-algebra automorphism of $L_K(V)$ satisfying $\sigma_p(e_2) = e_2 + e_1 p$,
$\sigma_p(e_1^*) = e_1^* - p e_2^*$, and fixing $A_E(e_1, e_2)$ pointwise. -/
theorem existsUnique_anickAutomorphism {e₁ e₂ : v ⟶ w} (hne : e₁ ≠ e₂)
    {p : RowFiniteLeavittPathAlgebra K V} (hp : p ∈ anickSubalgebra K e₁ e₂)
    (hwp : vertex (k := K) w * p = p * vertex w) :
    ∃! σ : RowFiniteLeavittPathAlgebra K V ≃ₐ[K] RowFiniteLeavittPathAlgebra K V,
      σ (arrow e₂) = arrow e₂ + arrow e₁ * p ∧
      σ (ghost e₁) = ghost e₁ - p * ghost e₂ ∧
      σ.symm (arrow e₂) = arrow e₂ - arrow e₁ * p ∧
      σ.symm (ghost e₁) = ghost e₁ + p * ghost e₂ ∧
      (∀ q ∈ anickSubalgebra K e₁ e₂, σ q = q) := by
  refine ⟨anickAutomorphism hne hp hwp, ⟨anickAutomorphism_arrow_second hne hp hwp,
    anickAutomorphism_ghost_first hne hp hwp, anickAutomorphism_symm_arrow_second hne hp hwp,
    anickAutomorphism_symm_ghost_first hne hp hwp,
    fun _ hq ↦ anickAutomorphism_eq_self_of_mem hne hp hwp hq⟩, ?_⟩
  rintro τ ⟨hτe₂, hτg₁, _, _, hτA⟩; apply AlgEquiv.ext; intro x
  have hhom : τ.toAlgHom = (anickAutomorphism hne hp hwp).toAlgHom := by
    apply RowFiniteLeavittPathAlgebra.algHom_ext
    · intro u; change τ (vertex u) = anickAutomorphism hne hp hwp (vertex u)
      rw [hτA _ (vertex_mem_anickSubalgebra e₁ e₂ u), anickAutomorphism_vertex]
    · intro a b f; change τ (arrow f) = anickAutomorphism hne hp hwp (arrow f)
      by_cases h2 : (⟨a, b, f⟩ : Quiver.Total V) = ⟨v, w, e₂⟩
      · rcases (by simpa [Quiver.Total.ext_iff] using h2 : a = v ∧ b = w ∧ HEq f e₂) with
          ⟨rfl, rfl, hf2⟩
        obtain rfl := eq_of_heq hf2; rw [hτe₂, anickAutomorphism_arrow_second]
      · rw [hτA _ (arrow_mem_anickSubalgebra e₁ e₂ f h2),
          anickAutomorphism_eq_self_of_mem hne hp hwp (arrow_mem_anickSubalgebra e₁ e₂ f h2)]
    · intro a b f; change τ (ghost f) = anickAutomorphism hne hp hwp (ghost f)
      by_cases h1 : (⟨a, b, f⟩ : Quiver.Total V) = ⟨v, w, e₁⟩
      · rcases (by simpa [Quiver.Total.ext_iff] using h1 : a = v ∧ b = w ∧ HEq f e₁) with
          ⟨rfl, rfl, hf1⟩
        obtain rfl := eq_of_heq hf1; rw [hτg₁, anickAutomorphism_ghost_first]
      · rw [hτA _ (ghost_mem_anickSubalgebra e₁ e₂ f h1),
          anickAutomorphism_eq_self_of_mem hne hp hwp (ghost_mem_anickSubalgebra e₁ e₂ f h1)]
  exact DFunLike.congr_fun hhom x

end CorollaryTwoFive

/-! ### 4. Proposition 2.6: Isomorphism $L_K(1, n) \cong L_K(R_n)$ -/

section PropositionTwoSix

private noncomputable def rosePetalEquiv (n : ℕ) :
    Fin n ≃ ((@WeightedRoseQuiver.base n) ⟶ WeightedRoseQuiver.base) :=
  let eHom : Fin n ≃ ((@WeightedRoseQuiver.base n) ⟶ WeightedRoseQuiver.base) :=
    (weightedRoseStarEquivFin n).symm.trans
      ⟨fun s ↦ s.2, fun f ↦ ⟨WeightedRoseQuiver.base, f⟩,
        fun s ↦ by rcases s with ⟨⟨⟩, _⟩; rfl, fun _ ↦ rfl⟩
  let _ : Fintype ((@WeightedRoseQuiver.base n) ⟶ WeightedRoseQuiver.base) :=
    Fintype.ofEquiv (Fin n) eHom
  Equiv.ofBijective (@rosePetal n)
    ((Fintype.bijective_iff_injective_and_card (@rosePetal n)).mpr
      ⟨rosePetal_injective, (Fintype.card_congr eHom).symm⟩)

private noncomputable def roseArrowToFin {n : ℕ} :
    ∀ {a b : WeightedRoseQuiver n}, (a ⟶ b) → Fin n
  | .base, .base, f => (rosePetalEquiv n).symm f

private theorem roseArrowToFin_rosePetal {n : ℕ} (i : Fin n) :
    roseArrowToFin (rosePetal i) = i := (rosePetalEquiv n).symm_apply_apply i

private theorem rosePetal_roseArrowToFin {n : ℕ}
    (f : (@WeightedRoseQuiver.base n) ⟶ WeightedRoseQuiver.base) :
    rosePetal (roseArrowToFin f) = f := (rosePetalEquiv n).apply_symm_apply f

private noncomputable def roseToLeavittOneN (K : Type w) [CommRing K] {n : ℕ} :
    RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n) →ₐ[K] LeavittAlgebraOneN K n :=
  let φ : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n) →ₙₐ[K] LeavittAlgebraOneN K n :=
    RowFiniteLeavittPathAlgebra.lift (fun _ ↦ (1 : LeavittAlgebraOneN K n))
      (fun {_ _} f ↦ LeavittAlgebraOneN.xGen K (roseArrowToFin f))
      (fun {_ _} f ↦ LeavittAlgebraOneN.yGen K (roseArrowToFin f))
      (fun _ ↦ one_mul 1) (fun {u₁ u₂} h ↦ False.elim (h (Subsingleton.elim u₁ u₂)))
      (fun {_ _} _ ↦ one_mul _) (fun {_ _} _ ↦ mul_one _)
      (fun {_ _} _ ↦ one_mul _) (fun {_ _} _ ↦ mul_one _)
      (fun {_ _} f ↦ LeavittAlgebraOneN.yGen_mul_xGen_self K (roseArrowToFin f))
      (fun {u} x y h ↦ by
        cases u; rcases x with ⟨⟨⟩, fx⟩; rcases y with ⟨⟨⟩, fy⟩
        exact LeavittAlgebraOneN.yGen_mul_xGen_of_ne K fun h' ↦ h (by
          have hfx := (rosePetalEquiv n).symm.injective h'; cases hfx; rfl))
      (fun {u} hu ↦ by
        cases u
        let F := (@Set.finite_univ (Quiver.Star (@WeightedRoseQuiver.base n))
          (isRegularVertex_iff_nonempty_star.mp hu).2).toFinset
        have hbij : (∑ x ∈ F, LeavittAlgebraOneN.xGen K (roseArrowToFin x.2) *
              LeavittAlgebraOneN.yGen K (roseArrowToFin x.2)) =
            ∑ i : Fin n, LeavittAlgebraOneN.xGen K i * LeavittAlgebraOneN.yGen K i := by
          refine Finset.sum_bij (fun x _ ↦ roseArrowToFin x.2) (fun _ _ ↦ Finset.mem_univ _)
            (fun x₁ _ x₂ _ h ↦ ?_) (fun i _ ↦ ⟨⟨WeightedRoseQuiver.base, rosePetal i⟩,
              by simp [F], roseArrowToFin_rosePetal i⟩) (fun _ _ ↦ rfl)
          rcases x₁ with ⟨⟨⟩, f₁⟩; rcases x₂ with ⟨⟨⟩, f₂⟩
          have hf := (rosePetalEquiv n).symm.injective h; cases hf; rfl
        exact hbij.trans (LeavittAlgebraOneN.sum_xGen_mul_yGen K n))
  upgradeToAlgHom φ (by
    rw [one_eq_sum_vertex, Finset.univ_unique, Unique.default_eq (@WeightedRoseQuiver.base n),
      Finset.sum_singleton]; exact lift_vertex ..)

private noncomputable def leavittOneNToRose (K : Type w) [CommRing K] {n : ℕ} (hn : 0 < n) :
    LeavittAlgebraOneN K n →ₐ[K] RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n) :=
  LeavittAlgebraOneN.liftAlgHom
    (fun i ↦ arrow (k := K) (rosePetal i)) (fun i ↦ ghost (k := K) (rosePetal i))
    (sum_arrow_mul_ghost_rosePetal K hn) fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ghost_mul_arrow_rosePetal_self]
      · rw [ite_eq_right hij, ghost_mul_arrow_rosePetal_of_ne K hij]

/-- **Proposition 2.6** (`\label{LA}`, `main.tex` lines 319–324) for all $n > 0$:
$L_K(1, n) \cong L_K(R_n)$ as unital $K$-algebras via $x_i \mapsto e_i$ and $y_i \mapsto e_i^*$. -/
noncomputable def leavittAlgebraOneNAlgEquivOfPos (K : Type w) [CommRing K] {n : ℕ} (hn : 0 < n) :
    LeavittAlgebraOneN K n ≃ₐ[K] RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n) :=
  AlgEquiv.ofAlgHom (leavittOneNToRose K hn) (roseToLeavittOneN K)
    (RowFiniteLeavittPathAlgebra.algHom_ext
      (fun u ↦ by cases u; change leavittOneNToRose K hn (roseToLeavittOneN K (vertex .base)) = _
                  rw [roseToLeavittOneN, upgradeToAlgHom_apply, lift_vertex, map_one,
                    vertex_weightedRose_base_eq_one]; rfl)
      (fun a b f ↦ by cases a; cases b
                      change leavittOneNToRose K hn (roseToLeavittOneN K (arrow f)) = _
                      rw [roseToLeavittOneN, upgradeToAlgHom_apply, lift_arrow, leavittOneNToRose,
                        LeavittAlgebraOneN.liftAlgHom_xGen, rosePetal_roseArrowToFin]; rfl)
      (fun a b f ↦ by cases a; cases b
                      change leavittOneNToRose K hn (roseToLeavittOneN K (ghost f)) = _
                      rw [roseToLeavittOneN, upgradeToAlgHom_apply, lift_ghost, leavittOneNToRose,
                        LeavittAlgebraOneN.liftAlgHom_yGen, rosePetal_roseArrowToFin]; rfl))
    (LeavittAlgebraOneN.algHom_ext
      (fun i ↦ by
        change roseToLeavittOneN K (leavittOneNToRose K hn (LeavittAlgebraOneN.xGen K i)) = _
        rw [leavittOneNToRose, LeavittAlgebraOneN.liftAlgHom_xGen, roseToLeavittOneN,
          upgradeToAlgHom_apply, lift_arrow, roseArrowToFin_rosePetal]; rfl)
      (fun i ↦ by
        change roseToLeavittOneN K (leavittOneNToRose K hn (LeavittAlgebraOneN.yGen K i)) = _
        rw [leavittOneNToRose, LeavittAlgebraOneN.liftAlgHom_yGen, roseToLeavittOneN,
          upgradeToAlgHom_apply, lift_ghost, roseArrowToFin_rosePetal]; rfl))

/-- **Proposition 2.6** (`\label{LA}`, `main.tex` lines 319–324): for $n \ge 2$,
$L_K(1, n) \cong L_K(R_n)$ as unital $K$-algebras via $x_i \mapsto e_i$ and $y_i \mapsto e_i^*$. -/
noncomputable def leavittAlgebraOneNAlgEquiv (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n) :
    LeavittAlgebraOneN K n ≃ₐ[K] RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n) :=
  leavittAlgebraOneNAlgEquivOfPos K (by omega)

section LeavittEquivAPI

variable (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n) (i : Fin n)

@[simp, grind =]
theorem leavittAlgebraOneNAlgEquiv_xGen :
    leavittAlgebraOneNAlgEquiv K hn (LeavittAlgebraOneN.xGen K i) = arrow (rosePetal i) := by
  change leavittOneNToRose K (by omega) (LeavittAlgebraOneN.xGen K i) = _
  rw [leavittOneNToRose, LeavittAlgebraOneN.liftAlgHom_xGen]

@[simp, grind =]
theorem leavittAlgebraOneNAlgEquiv_yGen :
    leavittAlgebraOneNAlgEquiv K hn (LeavittAlgebraOneN.yGen K i) = ghost (rosePetal i) := by
  change leavittOneNToRose K (by omega) (LeavittAlgebraOneN.yGen K i) = _
  rw [leavittOneNToRose, LeavittAlgebraOneN.liftAlgHom_yGen]

@[simp, grind =]
theorem leavittAlgebraOneNAlgEquiv_symm_arrow :
    (leavittAlgebraOneNAlgEquiv K hn).symm (arrow (rosePetal i)) = LeavittAlgebraOneN.xGen K i := by
  change roseToLeavittOneN K (arrow (rosePetal i)) = LeavittAlgebraOneN.xGen K i
  rw [roseToLeavittOneN, upgradeToAlgHom_apply, lift_arrow, roseArrowToFin_rosePetal]

@[simp, grind =]
theorem leavittAlgebraOneNAlgEquiv_symm_ghost :
    (leavittAlgebraOneNAlgEquiv K hn).symm (ghost (rosePetal i)) = LeavittAlgebraOneN.yGen K i := by
  change roseToLeavittOneN K (ghost (rosePetal i)) = LeavittAlgebraOneN.yGen K i
  rw [roseToLeavittOneN, upgradeToAlgHom_apply, lift_ghost, roseArrowToFin_rosePetal]

end LeavittEquivAPI

end PropositionTwoSix

/-! ### 5. Corollary 2.8: Anick-type automorphisms on $L_K(R_n)$ -/

section CorollaryTwoEight

variable {K : Type w} [Field K] {n : ℕ}

private theorem weightedRose_vertex_comm
    {p : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)} :
    vertex (k := K) (@WeightedRoseQuiver.base n) * p = p * vertex .base := by
  rw [vertex_weightedRose_base_eq_one, one_mul, mul_one]

section RoseAutoAPI

variable (hn : 2 ≤ n) {p : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)}
variable (hp : p ∈ anickRoseSubalgebra K hn)

/-- **Corollary 2.8** (`\label{Anicktype3}`, `main.tex` lines 338–350): for any $n \ge 2$, field
$K$, and $p \in A_{R_n}(e_1, e_2)$, construct the unique Anick-type automorphism $\sigma_p$ of
$L_K(R_n)$. -/
noncomputable def anickRoseAutomorphism :
    RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n) ≃ₐ[K]
      RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n) :=
  anickAutomorphism (petalOne_ne_petalTwo hn) hp weightedRose_vertex_comm

@[simp]
theorem anickRoseAutomorphism_petalTwo :
    anickRoseAutomorphism hn hp (arrow (petalTwo hn)) =
      arrow (petalTwo hn) + arrow (petalOne hn) * p :=
  anickAutomorphism_arrow_second (petalOne_ne_petalTwo hn) hp weightedRose_vertex_comm

@[simp]
theorem anickRoseAutomorphism_ghost_petalOne :
    anickRoseAutomorphism hn hp (ghost (petalOne hn)) =
      ghost (petalOne hn) - p * ghost (petalTwo hn) :=
  anickAutomorphism_ghost_first (petalOne_ne_petalTwo hn) hp weightedRose_vertex_comm

theorem anickRoseAutomorphism_symm_petalTwo :
    (anickRoseAutomorphism hn hp).symm (arrow (petalTwo hn)) =
      arrow (petalTwo hn) - arrow (petalOne hn) * p :=
  anickAutomorphism_symm_arrow_second (petalOne_ne_petalTwo hn) hp weightedRose_vertex_comm

theorem anickRoseAutomorphism_symm_ghost_petalOne :
    (anickRoseAutomorphism hn hp).symm (ghost (petalOne hn)) =
      ghost (petalOne hn) + p * ghost (petalTwo hn) :=
  anickAutomorphism_symm_ghost_first (petalOne_ne_petalTwo hn) hp weightedRose_vertex_comm

/-- Every element of $A_{R_n}(e_1, e_2)$ is fixed by $\sigma_p$ (`main.tex` line 346). -/
theorem anickRoseAutomorphism_eq_self_of_mem
    {q : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)}
    (hq : q ∈ anickRoseSubalgebra K hn) : anickRoseAutomorphism hn hp q = q :=
  anickAutomorphism_eq_self_of_mem (petalOne_ne_petalTwo hn) hp weightedRose_vertex_comm hq

/-- Every element of $A_{R_n}(e_1, e_2)$ is fixed by $\sigma_p^{-1}$ (`main.tex` line 346). -/
theorem anickRoseAutomorphism_symm_eq_self_of_mem
    {q : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)}
    (hq : q ∈ anickRoseSubalgebra K hn) : (anickRoseAutomorphism hn hp).symm q = q :=
  anickAutomorphism_symm_eq_self_of_mem (petalOne_ne_petalTwo hn) hp weightedRose_vertex_comm hq

/-- Inverse formula $\sigma_p^{-1} = \sigma_{-p}$ on $L_K(R_n)$ (`main.tex` lines 344–345). -/
@[simp]
theorem anickRoseAutomorphism_symm :
    (anickRoseAutomorphism hn hp).symm = anickRoseAutomorphism hn (Subalgebra.neg_mem _ hp) :=
  anickAutomorphism_symm (petalOne_ne_petalTwo hn) hp weightedRose_vertex_comm

end RoseAutoAPI

/-- **Corollary 2.8 uniqueness** (`main.tex` `\label{Anicktype3}`, lines 339–346): $\sigma_p$ is
the unique $K$-algebra automorphism of $L_K(R_n)$ satisfying $\sigma_p(e_2) = e_2 + e_1 p$,
$\sigma_p(e_1^*) = e_1^* - p e_2^*$, and fixing $A_{R_n}(e_1, e_2)$ pointwise. -/
theorem existsUnique_anickRoseAutomorphism (hn : 2 ≤ n)
    {p : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)}
    (hp : p ∈ anickRoseSubalgebra K hn) :
    ∃! σ : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n) ≃ₐ[K]
        RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n),
      σ (arrow (petalTwo hn)) = arrow (petalTwo hn) + arrow (petalOne hn) * p ∧
      σ (ghost (petalOne hn)) = ghost (petalOne hn) - p * ghost (petalTwo hn) ∧
      σ.symm (arrow (petalTwo hn)) = arrow (petalTwo hn) - arrow (petalOne hn) * p ∧
      σ.symm (ghost (petalOne hn)) = ghost (petalOne hn) + p * ghost (petalTwo hn) ∧
      (∀ q ∈ anickRoseSubalgebra K hn, σ q = q) :=
  existsUnique_anickAutomorphism (petalOne_ne_petalTwo hn) hp weightedRose_vertex_comm

/-- When $p = 0$, the Anick automorphism $\sigma_0$ is the identity automorphism. -/
@[simp]
theorem anickRoseAutomorphism_zero (hn : 2 ≤ n) :
    anickRoseAutomorphism hn (Subalgebra.zero_mem (anickRoseSubalgebra K hn)) = AlgEquiv.refl :=
  (existsUnique_anickRoseAutomorphism hn (Subalgebra.zero_mem (anickRoseSubalgebra K hn))).unique
    ⟨anickRoseAutomorphism_petalTwo hn _, anickRoseAutomorphism_ghost_petalOne hn _,
      anickRoseAutomorphism_symm_petalTwo hn _, anickRoseAutomorphism_symm_ghost_petalOne hn _,
      fun _ hq ↦ anickRoseAutomorphism_eq_self_of_mem hn _ hq⟩
    ⟨by simp, by simp, by simp, by simp, fun _ _ ↦ rfl⟩

end CorollaryTwoEight

end Papers.arxiv_2103_00698
