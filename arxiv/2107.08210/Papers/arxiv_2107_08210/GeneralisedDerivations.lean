module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Casas, Xabier García-Martínez,
   Natalia Pacheco-Rego, "On some properties of $\mathsf{Lie}$-centroids of Leibniz algebras",
   arXiv:2107.08210, https://arxiv.org/abs/2107.08210. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08210.Preliminaries
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.Projection

/-!
# Generalised Lie-Derivations and Quasi-Lie-Centroids

Section 4 of Casas–García-Martínez–Pacheco-Rego, *On some properties of $\mathsf{Lie}$-centroids
of Leibniz algebras* (`arXiv:2107.08210`), formalizing generalised $\mathsf{Lie}$-derivations,
quasi-$\mathsf{Lie}$-derivations, quasi-$\mathsf{Lie}$-centroids, their concrete examples, bracket
relations, direct-sum decompositions, the Lie closure of the quasi-$\mathsf{Lie}$-centroid, and the
counterexample and sharp repair for the claimed intersection characterization of
$\Gamma^{\mathsf{Lie}}$.

## Main declarations

- `Papers.arxiv_2107_08210.IsGenLieDerivation`,
  `Papers.arxiv_2107_08210.IsQuasiLieDerivation`,
  `Papers.arxiv_2107_08210.IsQuasiLieCentroid`: defining predicates and submodule/Lie-subalgebra
  bundles `genLieDerivSubmodule`, `genLieDerivLieSubalgebra`, `quasiLieDerivSubmodule`,
  `quasiLieDerivLieSubalgebra`, and `quasiLieCentroidSubmodule`, together with the inclusion tower.
- `Papers.arxiv_2107_08210.affineLeibniz2D_ex42a_mem_quasiLieDeriv`,
  `Papers.arxiv_2107_08210.affineLeibniz2D_ex42b_mem_genLieDeriv`,
  `Papers.arxiv_2107_08210.affineLeibniz2D_ex44_mem_quasiLieCentroid`: 2-dimensional separating
  examples on `AffineLeibniz2D R`.
- `Papers.arxiv_2107_08210.lieBracket_mem_lieCentroid_of_mem_lieDeriv`,
  `Papers.arxiv_2107_08210.lieBracket_mem_quasiLieDeriv_of_mem_quasiLieCentroid`,
  `Papers.arxiv_2107_08210.lieCentroidSubmodule_le_quasiLieDerivSubmodule`: commutator and
  inclusion relations among derivations, quasi-derivations, centroids, and quasi-centroids.
- `Papers.arxiv_2107_08210.not_forall_quasiLieDeriv_inf_quasiLieCentroid_le_lieCentroid`,
  `Papers.arxiv_2107_08210.mem_lieCentroidSubmodule_iff_quasiLieCentroid_and_exists_agree`,
  `Papers.arxiv_2107_08210.mem_lieCentroidSubmodule_iff_quasiLieCentroid_and_two_smul`:
  disproof of $\mathsf{QDer}^{\mathsf{Lie}} \cap \mathsf{Q}\Gamma^{\mathsf{Lie}} \subseteq
  \Gamma^{\mathsf{Lie}}$ via `SqLeibniz2D K 1`, and the sharp repaired characterization.
- `Papers.arxiv_2107_08210.lieCenter_eq_sup_of_isCompl`,
  `Papers.arxiv_2107_08210.lieDerivLieEquivProd`,
  `Papers.arxiv_2107_08210.genLieDerivLieEquivProd`,
  `Papers.arxiv_2107_08210.quasiLieDerivLieEquivProd`,
  `Papers.arxiv_2107_08210.lieCentroidAlgEquivProd`,
  `Papers.arxiv_2107_08210.quasiLieCentroidEquivProd`: direct-sum ideal decompositions.
- `Papers.arxiv_2107_08210.quasiCentroidLieClosure`,
  `Papers.arxiv_2107_08210.quasiCentroidLieClosure_le_genLieDerivLieSubalgebra`: the Lie
  subalgebra $\mathsf{Q}\Gamma^{\mathsf{Lie}} + [\mathsf{Q}\Gamma^{\mathsf{Lie}},
  \mathsf{Q}\Gamma^{\mathsf{Lie}}] \le \mathsf{GenDer}^{\mathsf{Lie}}$.

## Source correspondence

- `main.tex` (Section 4, lines 348–531).

## Formalization notes

- At `main.tex` lines 457–466, the reverse inclusion
  $\mathsf{QDer}^{\mathsf{Lie}}(\mathfrak{g}) \cap \mathsf{Q}\Gamma^{\mathsf{Lie}}(\mathfrak{g})
  \subseteq \Gamma^{\mathsf{Lie}}(\mathfrak{g})$ does not hold in general: the proof infers
  $f' = 2f$ from $f'([x, y]_{\mathsf{Lie}}) = 2[f(x), y]_{\mathsf{Lie}}$, which only constrains
  $f'$ on $\gamma_2^{\mathsf{Lie}}(\mathfrak{g})$. On `SqLeibniz2D K 1` (for any field `K` with
  `(2 : K) ≠ 0`, e.g., `ℚ`), the endomorphism `SqLeibniz2D.mat 0 0 0 1` lies in
  $\mathsf{QDer}^{\mathsf{Lie}} \cap \mathsf{Q}\Gamma^{\mathsf{Lie}}$ (witnessed by
  `2 • LinearMap.id`) but not in $\Gamma^{\mathsf{Lie}}$. The sharp repair adds the agreement
  condition $f'(x) = 2 d(x)$ for all $x \in \gamma_2^{\mathsf{Lie}}(\mathfrak{g})$.
- At `main.tex` line 375, the auxiliary maps $f'$ and $f''$ are
  listed in swapped order: taking $f' = \mathrm{mat}(0, -1, 0, -1)$ and
  $f'' = \mathrm{mat}(0, 1, 0, 0)$ fails at $(e_1, e_2)$ over any nontrivial commutative ring and at
  $(e_2, e_2)$ whenever $2 \neq 0$, whereas the swapped assignment $f' = \mathrm{mat}(0, 1, 0, 0)$
  and $f'' = \mathrm{mat}(0, -1, 0, -1)$ satisfies the defining identity identically.
-/

@[expose] public section

namespace Papers.arxiv_2107_08210

open scoped Papers.arxiv_2107_08210

universe u v

/-! ### 1. Generalised Lie-derivations, quasi-Lie-derivations, and quasi-Lie-centroids -/

section Definitions

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- A linear map `f : L →ₗ[R] L` is a generalised $\mathsf{Lie}$-derivation if there exist linear
maps `f', f'' : L →ₗ[R] L` such that
`lieBracket (f x) y + lieBracket x (f'' y) = f' (lieBracket x y)` for all `x, y : L`. -/
def IsGenLieDerivation (f : L →ₗ[R] L) : Prop :=
  ∃ f' f'' : L →ₗ[R] L,
    ∀ x y : L, lieBracket (f x) y + lieBracket x (f'' y) = f' (lieBracket x y)

@[simp] theorem isGenLieDerivation_iff {f : L →ₗ[R] L} :
    IsGenLieDerivation f ↔
      ∃ f' f'' : L →ₗ[R] L,
        ∀ x y : L, lieBracket (f x) y + lieBracket x (f'' y) = f' (lieBracket x y) :=
  Iff.rfl

/-- A linear map `f : L →ₗ[R] L` is a quasi-$\mathsf{Lie}$-derivation if there exists a linear
map `f' : L →ₗ[R] L` such that
`lieBracket (f x) y + lieBracket x (f y) = f' (lieBracket x y)` for all `x, y : L`. -/
def IsQuasiLieDerivation (f : L →ₗ[R] L) : Prop :=
  ∃ f' : L →ₗ[R] L,
    ∀ x y : L, lieBracket (f x) y + lieBracket x (f y) = f' (lieBracket x y)

@[simp] theorem isQuasiLieDerivation_iff {f : L →ₗ[R] L} :
    IsQuasiLieDerivation f ↔
      ∃ f' : L →ₗ[R] L,
        ∀ x y : L, lieBracket (f x) y + lieBracket x (f y) = f' (lieBracket x y) :=
  Iff.rfl

/-- A linear map `d : L →ₗ[R] L` lies in the quasi-$\mathsf{Lie}$-centroid if
`lieBracket (d x) y = lieBracket x (d y)` for all `x, y : L`. -/
def IsQuasiLieCentroid (d : L →ₗ[R] L) : Prop :=
  ∀ x y : L, lieBracket (d x) y = lieBracket x (d y)

@[simp] theorem isQuasiLieCentroid_iff {d : L →ₗ[R] L} :
    IsQuasiLieCentroid d ↔ ∀ x y : L, lieBracket (d x) y = lieBracket x (d y) :=
  Iff.rfl

/-- Every $\mathsf{Lie}$-derivation is a quasi-$\mathsf{Lie}$-derivation. -/
theorem IsLieDerivation.isQuasiLieDerivation {f : L →ₗ[R] L} (hf : IsLieDerivation f) :
    IsQuasiLieDerivation f :=
  ⟨f, fun x y ↦ (hf x y).symm⟩

/-- Every quasi-$\mathsf{Lie}$-derivation is a generalised $\mathsf{Lie}$-derivation. -/
theorem IsQuasiLieDerivation.isGenLieDerivation {f : L →ₗ[R] L} (hf : IsQuasiLieDerivation f) :
    IsGenLieDerivation f :=
  let ⟨f', hf'⟩ := hf
  ⟨f', f, hf'⟩

/-- Every $\mathsf{Lie}$-centroid map is a quasi-$\mathsf{Lie}$-centroid map. -/
theorem IsLieCentroid.isQuasiLieCentroid {d : L →ₗ[R] L} (hd : IsLieCentroid d) :
    IsQuasiLieCentroid d := fun x y ↦
  (hd x y).1.symm.trans (hd x y).2

/-- Every quasi-$\mathsf{Lie}$-centroid map is a generalised $\mathsf{Lie}$-derivation. -/
theorem IsQuasiLieCentroid.isGenLieDerivation {d : L →ₗ[R] L} (hd : IsQuasiLieCentroid d) :
    IsGenLieDerivation d :=
  ⟨0, -d, fun x y ↦ by simp [hd x y]⟩

private theorem genLie_comp_aux {f₁ f₂ f₁' f₂' f₁'' f₂'' : L →ₗ[R] L}
    (h₁ : ∀ x y : L, lieBracket (f₁ x) y + lieBracket x (f₁'' y) = f₁' (lieBracket x y))
    (h₂ : ∀ x y : L, lieBracket (f₂ x) y + lieBracket x (f₂'' y) = f₂' (lieBracket x y))
    (x y : L) :
    lieBracket (f₁ (f₂ x)) y - lieBracket x (f₂'' (f₁'' y)) =
      f₁' (f₂' (lieBracket x y)) - f₁' (lieBracket x (f₂'' y)) -
        f₂' (lieBracket x (f₁'' y)) := by
  have ha := eq_sub_of_add_eq (h₁ (f₂ x) y)
  have hb := eq_sub_of_add_eq (h₂ x (f₁'' y))
  have hc := eq_sub_of_add_eq (h₂ x y)
  rw [ha, hc, map_sub, hb]
  abel

private theorem genLie_lie_aux {f₁ f₂ f₁' f₂' f₁'' f₂'' : L →ₗ[R] L}
    (h₁ : ∀ x y : L, lieBracket (f₁ x) y + lieBracket x (f₁'' y) = f₁' (lieBracket x y))
    (h₂ : ∀ x y : L, lieBracket (f₂ x) y + lieBracket x (f₂'' y) = f₂' (lieBracket x y))
    (x y : L) :
    lieBracket ((f₁ * f₂ - f₂ * f₁) x) y + lieBracket x ((f₁'' * f₂'' - f₂'' * f₁'') y) =
      (f₁' * f₂' - f₂' * f₁') (lieBracket x y) := by
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, sub_lieBracket, lieBracket_sub]
  have h12 := genLie_comp_aux h₁ h₂ x y
  have h21 := genLie_comp_aux h₂ h₁ x y
  have hsub :
      (lieBracket (f₁ (f₂ x)) y - lieBracket x (f₂'' (f₁'' y))) -
        (lieBracket (f₂ (f₁ x)) y - lieBracket x (f₁'' (f₂'' y))) =
      (f₁' (f₂' (lieBracket x y)) - f₁' (lieBracket x (f₂'' y)) -
          f₂' (lieBracket x (f₁'' y))) -
        (f₂' (f₁' (lieBracket x y)) - f₂' (lieBracket x (f₁'' y)) -
          f₁' (lieBracket x (f₂'' y))) := by
    rw [h12, h21]
  calc
    lieBracket (f₁ (f₂ x)) y - lieBracket (f₂ (f₁ x)) y +
        (lieBracket x (f₁'' (f₂'' y)) - lieBracket x (f₂'' (f₁'' y)))
      = (lieBracket (f₁ (f₂ x)) y - lieBracket x (f₂'' (f₁'' y))) -
          (lieBracket (f₂ (f₁ x)) y - lieBracket x (f₁'' (f₂'' y))) := by abel
    _ = (f₁' (f₂' (lieBracket x y)) - f₁' (lieBracket x (f₂'' y)) -
            f₂' (lieBracket x (f₁'' y))) -
          (f₂' (f₁' (lieBracket x y)) - f₂' (lieBracket x (f₁'' y)) -
            f₁' (lieBracket x (f₂'' y))) := hsub
    _ = f₁' (f₂' (lieBracket x y)) - f₂' (f₁' (lieBracket x y)) := by abel

variable (R L)

/-- The `R`-submodule of generalised $\mathsf{Lie}$-derivations `GenDer^Lie(L)`. -/
def genLieDerivSubmodule : Submodule R (Module.End R L) where
  carrier := {f | IsGenLieDerivation f}
  zero_mem' := ⟨0, 0, fun _ _ ↦ by simp⟩
  add_mem' {f₁ f₂} hf₁ hf₂ :=
    let ⟨f₁', f₁'', h₁⟩ := hf₁
    let ⟨f₂', f₂'', h₂⟩ := hf₂
    ⟨f₁' + f₂', f₁'' + f₂'', fun x y ↦ by
      simp only [LinearMap.add_apply, add_lieBracket, lieBracket_add]
      calc
        lieBracket (f₁ x) y + lieBracket (f₂ x) y +
            (lieBracket x (f₁'' y) + lieBracket x (f₂'' y))
          = (lieBracket (f₁ x) y + lieBracket x (f₁'' y)) +
              (lieBracket (f₂ x) y + lieBracket x (f₂'' y)) := by abel
        _ = f₁' (lieBracket x y) + f₂' (lieBracket x y) := by rw [h₁ x y, h₂ x y]⟩
  smul_mem' r f hf :=
    let ⟨f', f'', h⟩ := hf
    ⟨r • f', r • f'', fun x y ↦ by
      simp only [LinearMap.smul_apply, smul_lieBracket, lieBracket_smul, ← smul_add, h x y]⟩

@[simp] theorem mem_genLieDerivSubmodule_iff {f : Module.End R L} :
    f ∈ genLieDerivSubmodule R L ↔ IsGenLieDerivation f :=
  Iff.rfl

/-- The Lie subalgebra `GenDer^Lie(L) ≤ End_R(L)` of generalised $\mathsf{Lie}$-derivations. -/
def genLieDerivLieSubalgebra : LieSubalgebra R (Module.End R L) :=
  { genLieDerivSubmodule R L with
    lie_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ by
      obtain ⟨f₁', f₁'', h₁⟩ := hf₁
      obtain ⟨f₂', f₂'', h₂⟩ := hf₂
      exact ⟨⁅f₁', f₂'⁆, ⁅f₁'', f₂''⁆, genLie_lie_aux h₁ h₂⟩ }

@[simp] theorem genLieDerivLieSubalgebra_toSubmodule :
    (genLieDerivLieSubalgebra R L : Submodule R (Module.End R L)) = genLieDerivSubmodule R L :=
  rfl

@[simp] theorem mem_genLieDerivLieSubalgebra_iff {f : Module.End R L} :
    f ∈ genLieDerivLieSubalgebra R L ↔ IsGenLieDerivation f :=
  Iff.rfl

/-- The `R`-submodule of quasi-$\mathsf{Lie}$-derivations `QDer^Lie(L)`. -/
def quasiLieDerivSubmodule : Submodule R (Module.End R L) where
  carrier := {f | IsQuasiLieDerivation f}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' {f₁ f₂} hf₁ hf₂ :=
    let ⟨f₁', h₁⟩ := hf₁
    let ⟨f₂', h₂⟩ := hf₂
    ⟨f₁' + f₂', fun x y ↦ by
      simp only [LinearMap.add_apply, add_lieBracket, lieBracket_add]
      calc
        lieBracket (f₁ x) y + lieBracket (f₂ x) y + (lieBracket x (f₁ y) + lieBracket x (f₂ y))
          = (lieBracket (f₁ x) y + lieBracket x (f₁ y)) +
              (lieBracket (f₂ x) y + lieBracket x (f₂ y)) := by abel
        _ = f₁' (lieBracket x y) + f₂' (lieBracket x y) := by rw [h₁ x y, h₂ x y]⟩
  smul_mem' r f hf :=
    let ⟨f', h⟩ := hf
    ⟨r • f', fun x y ↦ by
      simp only [LinearMap.smul_apply, smul_lieBracket, lieBracket_smul, ← smul_add, h x y]⟩

@[simp] theorem mem_quasiLieDerivSubmodule_iff {f : Module.End R L} :
    f ∈ quasiLieDerivSubmodule R L ↔ IsQuasiLieDerivation f :=
  Iff.rfl

/-- The Lie subalgebra `QDer^Lie(L) ≤ End_R(L)` of quasi-$\mathsf{Lie}$-derivations. -/
def quasiLieDerivLieSubalgebra : LieSubalgebra R (Module.End R L) :=
  { quasiLieDerivSubmodule R L with
    lie_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ by
      obtain ⟨f₁', h₁⟩ := hf₁
      obtain ⟨f₂', h₂⟩ := hf₂
      exact ⟨⁅f₁', f₂'⁆, genLie_lie_aux h₁ h₂⟩ }

@[simp] theorem quasiLieDerivLieSubalgebra_toSubmodule :
    (quasiLieDerivLieSubalgebra R L : Submodule R (Module.End R L)) = quasiLieDerivSubmodule R L :=
  rfl

@[simp] theorem mem_quasiLieDerivLieSubalgebra_iff {f : Module.End R L} :
    f ∈ quasiLieDerivLieSubalgebra R L ↔ IsQuasiLieDerivation f :=
  Iff.rfl

/-- The `R`-submodule of quasi-$\mathsf{Lie}$-centroid maps `QΓ^Lie(L)`. -/
def quasiLieCentroidSubmodule : Submodule R (Module.End R L) where
  carrier := {d | IsQuasiLieCentroid d}
  zero_mem' _ _ := by simp
  add_mem' {d₁ d₂} hd₁ hd₂ x y := by
    simp only [LinearMap.add_apply, add_lieBracket, lieBracket_add, hd₁ x y, hd₂ x y]
  smul_mem' r d hd x y := by
    simp only [LinearMap.smul_apply, smul_lieBracket, lieBracket_smul, hd x y]

@[simp] theorem mem_quasiLieCentroidSubmodule_iff {d : Module.End R L} :
    d ∈ quasiLieCentroidSubmodule R L ↔ IsQuasiLieCentroid d :=
  Iff.rfl

/-- Inclusion `Der_z^Lie(L) ≤ Der^Lie(L)`. -/
theorem lieCentralDerivSubmodule_le_lieDerivSubmodule :
    lieCentralDerivSubmodule R L ≤ lieDerivSubmodule R L :=
  fun _ hd ↦ hd.1

/-- Inclusion `Der^Lie(L) ≤ QDer^Lie(L)`. -/
theorem lieDerivSubmodule_le_quasiLieDerivSubmodule :
    lieDerivSubmodule R L ≤ quasiLieDerivSubmodule R L :=
  fun _ hd ↦ hd.isQuasiLieDerivation

/-- Inclusion `QDer^Lie(L) ≤ GenDer^Lie(L)`. -/
theorem quasiLieDerivSubmodule_le_genLieDerivSubmodule :
    quasiLieDerivSubmodule R L ≤ genLieDerivSubmodule R L :=
  fun _ hd ↦ hd.isGenLieDerivation

/-- Inclusion `Γ^Lie(L) ≤ QΓ^Lie(L)`. -/
theorem lieCentroidSubmodule_le_quasiLieCentroidSubmodule :
    lieCentroidSubmodule R L ≤ quasiLieCentroidSubmodule R L :=
  fun _ hd ↦ hd.isQuasiLieCentroid

/-- Inclusion `QΓ^Lie(L) ≤ GenDer^Lie(L)`. -/
theorem quasiLieCentroidSubmodule_le_genLieDerivSubmodule :
    quasiLieCentroidSubmodule R L ≤ genLieDerivSubmodule R L :=
  fun _ hd ↦ hd.isGenLieDerivation

/-- Lie subalgebra inclusion `Der_z^Lie(L) ≤ Der^Lie(L)`. -/
theorem lieCentralDerivLieSubalgebra_le_lieDerivLieSubalgebra :
    lieCentralDerivLieSubalgebra R L ≤ lieDerivLieSubalgebra R L :=
  lieCentralDerivSubmodule_le_lieDerivSubmodule R L

/-- Lie subalgebra inclusion `Der^Lie(L) ≤ QDer^Lie(L)`. -/
theorem lieDerivLieSubalgebra_le_quasiLieDerivLieSubalgebra :
    lieDerivLieSubalgebra R L ≤ quasiLieDerivLieSubalgebra R L :=
  lieDerivSubmodule_le_quasiLieDerivSubmodule R L

/-- Lie subalgebra inclusion `QDer^Lie(L) ≤ GenDer^Lie(L)`. -/
theorem quasiLieDerivLieSubalgebra_le_genLieDerivLieSubalgebra :
    quasiLieDerivLieSubalgebra R L ≤ genLieDerivLieSubalgebra R L :=
  quasiLieDerivSubmodule_le_genLieDerivSubmodule R L

end Definitions

/-! ### 2. Concrete 2-dimensional examples on `AffineLeibniz2D` -/

section Examples2D

variable (R : Type u) [CommRing R]

/-- The matrix `[[0, 0], [0, 1]]` is a quasi-$\mathsf{Lie}$-derivation of `AffineLeibniz2D R`
(witnessed by `[[1, 1], [0, 1]]`). -/
theorem affineLeibniz2D_ex42a_mem_quasiLieDeriv :
    AffineLeibniz2D.mat (0 : R) 0 0 1 ∈ quasiLieDerivSubmodule R (AffineLeibniz2D R) := by
  refine ⟨AffineLeibniz2D.mat 1 1 0 1, fun x y ↦ ?_⟩
  ext <;> simp; ring

/-- Over a nontrivial ring `R`, `[[0, 0], [0, 1]]` is not a $\mathsf{Lie}$-derivation of
`AffineLeibniz2D R`. -/
theorem affineLeibniz2D_ex42a_not_mem_lieDeriv [Nontrivial R] :
    AffineLeibniz2D.mat (0 : R) 0 0 1 ∉ lieDerivSubmodule R (AffineLeibniz2D R) := by
  intro hd
  have h := congrArg AffineLeibniz2D.fst (hd ⟨1, 0⟩ ⟨0, 1⟩)
  simp at h

/-- The matrix `[[1, 1], [0, 0]]` is a generalised $\mathsf{Lie}$-derivation of `AffineLeibniz2D R`,
witnessed by `f' = [[0, 1], [0, 0]]` and `f'' = [[0, -1], [0, -1]]`. -/
theorem affineLeibniz2D_ex42b_mem_genLieDeriv :
    AffineLeibniz2D.mat (1 : R) 1 0 0 ∈ genLieDerivSubmodule R (AffineLeibniz2D R) := by
  refine ⟨AffineLeibniz2D.mat 0 1 0 0, AffineLeibniz2D.mat 0 (-1) 0 (-1), fun x y ↦ ?_⟩
  ext <;> simp; ring

/-- Evaluating the swapped auxiliary pair `(f', f'') = (mat 0 (-1) 0 (-1), mat 0 1 0 0)` at
`(e₁, e₂)` fails over any nontrivial commutative ring `R`. -/
theorem affineLeibniz2D_ex42b_swapped_ne_e1_e2 [Nontrivial R] :
    lieBracket (AffineLeibniz2D.mat (1 : R) 1 0 0 ⟨1, 0⟩) ⟨0, 1⟩ +
        lieBracket ⟨1, 0⟩ (AffineLeibniz2D.mat 0 1 0 0 ⟨0, 1⟩) ≠
      AffineLeibniz2D.mat 0 (-1) 0 (-1) (lieBracket ⟨1, 0⟩ ⟨0, 1⟩) := by
  intro h
  have hfst := congrArg AffineLeibniz2D.fst h
  simp at hfst

/-- Evaluating the swapped auxiliary pair `(f', f'') = (mat 0 (-1) 0 (-1), mat 0 1 0 0)` at
`(e₂, e₂)` fails whenever `(2 : R) ≠ 0` (such as under the standing `1/2 ∈ K` assumption). -/
theorem affineLeibniz2D_ex42b_swapped_ne_e2_e2 (h2 : (2 : R) ≠ 0) :
    lieBracket (AffineLeibniz2D.mat (1 : R) 1 0 0 ⟨0, 1⟩) ⟨0, 1⟩ +
        lieBracket ⟨0, 1⟩ (AffineLeibniz2D.mat 0 1 0 0 ⟨0, 1⟩) ≠
      AffineLeibniz2D.mat 0 (-1) 0 (-1) (lieBracket ⟨0, 1⟩ ⟨0, 1⟩) := by
  intro h
  have hbr : lieBracket (⟨0, 1⟩ : AffineLeibniz2D R) ⟨0, 1⟩ = 0 := by ext <;> simp
  rw [hbr, map_zero] at h
  have hfst := congrArg AffineLeibniz2D.fst h
  simp only [AffineLeibniz2D.add_fst, AffineLeibniz2D.lieBracket_fst,
    AffineLeibniz2D.mat_fst, AffineLeibniz2D.mat_snd, mul_zero, mul_one, add_zero, zero_add,
    AffineLeibniz2D.zero_fst] at hfst
  exact h2 (by rw [← one_add_one_eq_two]; exact hfst)

/-- Whenever `(2 : R) ≠ 0`, `[[1, 1], [0, 0]]` is not a quasi-$\mathsf{Lie}$-derivation of
`AffineLeibniz2D R`. (In characteristic `2`, it lies in `QDer^Lie` via `f' = id`.) -/
theorem affineLeibniz2D_ex42b_not_mem_quasiLieDeriv (h2 : (2 : R) ≠ 0) :
    AffineLeibniz2D.mat (1 : R) 1 0 0 ∉ quasiLieDerivSubmodule R (AffineLeibniz2D R) := by
  rintro ⟨f', hf'⟩
  have h := congrArg AffineLeibniz2D.fst (hf' ⟨0, 1⟩ ⟨0, 1⟩)
  have hbr : lieBracket (⟨0, 1⟩ : AffineLeibniz2D R) ⟨0, 1⟩ = 0 := by ext <;> simp
  rw [hbr, map_zero] at h
  simp only [AffineLeibniz2D.add_fst, AffineLeibniz2D.lieBracket_fst,
    AffineLeibniz2D.mat_fst, AffineLeibniz2D.mat_snd, mul_zero, mul_one, add_zero, zero_add,
    AffineLeibniz2D.zero_fst] at h
  exact h2 (by rw [← one_add_one_eq_two]; exact h)

/-- Every matrix `[[a, b], [c, a]]` belongs to the quasi-$\mathsf{Lie}$-centroid of
`AffineLeibniz2D R`. -/
theorem affineLeibniz2D_ex44_mem_quasiLieCentroid (a b c : R) :
    AffineLeibniz2D.mat a b c a ∈ quasiLieCentroidSubmodule R (AffineLeibniz2D R) := by
  intro x y
  ext <;> simp; ring

end Examples2D

/-! ### 3. Bracket relations and commutator inclusions -/

section BracketRelations

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- The Lie bracket of a $\mathsf{Lie}$-derivation and a $\mathsf{Lie}$-centroid map lies in the
$\mathsf{Lie}$-centroid. -/
theorem lieBracket_mem_lieCentroid_of_mem_lieDeriv :
    ∀ d ∈ lieDerivSubmodule R L, ∀ d' ∈ lieCentroidSubmodule R L,
      ⁅d, d'⁆ ∈ lieCentroidSubmodule R L := by
  intro d hd d' hd'
  rw [Subalgebra.mem_toSubmodule, mem_lieCentroidSubalgebra_iff, isLieCentroid_iff_left]
  intro x y
  change (d * d' - d' * d) (lieBracket x y) = lieBracket ((d * d' - d' * d) x) y
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, sub_lieBracket]
  rw [(hd' x y).1, hd (d' x) y, hd x y, map_add, (hd' (d x) y).1, (hd' x (d y)).1]
  abel

/-- The Lie bracket of a quasi-$\mathsf{Lie}$-centroid map and a quasi-$\mathsf{Lie}$-derivation
lies in the quasi-$\mathsf{Lie}$-centroid. -/
theorem lieBracket_mem_quasiLieCentroid_of_mem_quasiLieCentroid_of_mem_quasiLieDeriv :
    ∀ d ∈ quasiLieCentroidSubmodule R L, ∀ d' ∈ quasiLieDerivSubmodule R L,
      ⁅d, d'⁆ ∈ quasiLieCentroidSubmodule R L := by
  intro d hd d' hd' x y
  obtain ⟨d₁, hd₁⟩ := hd'
  change lieBracket ((d * d' - d' * d) x) y = lieBracket x ((d * d' - d' * d) y)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, sub_lieBracket, lieBracket_sub]
  have h1 : lieBracket (d (d' x)) y = lieBracket (d' x) (d y) := hd (d' x) y
  have h2 : lieBracket (d' (d x)) y = d₁ (lieBracket (d x) y) - lieBracket (d x) (d' y) :=
    eq_sub_of_add_eq (hd₁ (d x) y)
  have h3 : lieBracket x (d (d' y)) = lieBracket (d x) (d' y) := (hd x (d' y)).symm
  have h4 : lieBracket x (d' (d y)) = d₁ (lieBracket x (d y)) - lieBracket (d' x) (d y) :=
    eq_sub_of_add_eq' (hd₁ x (d y))
  rw [h1, h2, h3, h4, hd x y]
  abel

/-- The Lie bracket of a quasi-$\mathsf{Lie}$-derivation and a quasi-$\mathsf{Lie}$-centroid map
lies in the quasi-$\mathsf{Lie}$-centroid. -/
theorem lieBracket_mem_quasiLieCentroid_of_mem_quasiLieDeriv_of_mem_quasiLieCentroid :
    ∀ d ∈ quasiLieCentroidSubmodule R L, ∀ d' ∈ quasiLieDerivSubmodule R L,
      ⁅d', d⁆ ∈ quasiLieCentroidSubmodule R L := by
  intro d hd d' hd'
  rw [← lie_skew]
  exact (quasiLieCentroidSubmodule R L).neg_mem
    (lieBracket_mem_quasiLieCentroid_of_mem_quasiLieCentroid_of_mem_quasiLieDeriv d hd d' hd')

/-- The Lie bracket of two quasi-$\mathsf{Lie}$-centroid maps is a quasi-$\mathsf{Lie}$-
derivation. -/
theorem lieBracket_mem_quasiLieDeriv_of_mem_quasiLieCentroid :
    ∀ d ∈ quasiLieCentroidSubmodule R L, ∀ d' ∈ quasiLieCentroidSubmodule R L,
      ⁅d, d'⁆ ∈ quasiLieDerivSubmodule R L := by
  intro d hd d' hd'
  refine ⟨0, fun x y ↦ ?_⟩
  change lieBracket ((d * d' - d' * d) x) y + lieBracket x ((d * d' - d' * d) y) =
    (0 : Module.End R L) (lieBracket x y)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, sub_lieBracket, lieBracket_sub,
    LinearMap.zero_apply]
  rw [hd (d' x) y, hd' (d x) y, ← hd x (d' y), ← hd' x (d y)]
  abel

variable (R L)

/-- Every $\mathsf{Lie}$-centroid map is a quasi-$\mathsf{Lie}$-derivation (with `f' = 2 • d`). -/
theorem lieCentroidSubmodule_le_quasiLieDerivSubmodule :
    lieCentroidSubmodule R L ≤ quasiLieDerivSubmodule R L := by
  intro d hd
  refine ⟨(2 : R) • d, fun x y ↦ ?_⟩
  rw [LinearMap.smul_apply, ← (hd x y).1, ← (hd x y).2, two_smul]

/-- The sum `QDer^Lie(L) + QΓ^Lie(L)` is contained in `GenDer^Lie(L)`. -/
theorem quasiLieDerivSubmodule_add_quasiLieCentroidSubmodule_le_genLieDerivSubmodule :
    quasiLieDerivSubmodule R L + quasiLieCentroidSubmodule R L ≤ genLieDerivSubmodule R L := by
  rw [Submodule.add_eq_sup]
  exact sup_le (quasiLieDerivSubmodule_le_genLieDerivSubmodule R L)
    (quasiLieCentroidSubmodule_le_genLieDerivSubmodule R L)

variable {R L}

/-- The commutator of a $\mathsf{Lie}$-centroid map and a quasi-$\mathsf{Lie}$-centroid map takes
values in the $\mathsf{Lie}$-centre `Z^Lie(L)`. -/
theorem range_lieBracket_le_lieCenter_of_mem_lieCentroid_of_mem_quasiLieCentroid :
    ∀ d ∈ lieCentroidSubmodule R L, ∀ d' ∈ quasiLieCentroidSubmodule R L,
      LinearMap.range ⁅d, d'⁆ ≤ (lieCenter R L).toSubmodule := by
  intro d hd d' hd' _ ⟨x, hx⟩
  subst hx
  rw [RightLeibnizIdeal.mem_toSubmodule, mem_lieCenter_iff_left]
  intro y
  change lieBracket ((d * d' - d' * d) x) y = 0
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, sub_lieBracket]
  rw [← (hd (d' x) y).1, hd' x y, (hd x (d' y)).1, hd' (d x) y, sub_self]

/-- When `Z^Lie(L) = ⊥`, every $\mathsf{Lie}$-centroid map commutes with every
quasi-$\mathsf{Lie}$-centroid map. -/
theorem lieBracket_eq_zero_of_mem_lieCentroid_of_mem_quasiLieCentroid (hZ : lieCenter R L = ⊥) :
    ∀ d ∈ lieCentroidSubmodule R L, ∀ d' ∈ quasiLieCentroidSubmodule R L, ⁅d, d'⁆ = 0 := by
  intro d hd d' hd'
  ext x
  have hx : ⁅d, d'⁆ x ∈ (lieCenter R L).toSubmodule :=
    range_lieBracket_le_lieCenter_of_mem_lieCentroid_of_mem_quasiLieCentroid d hd d' hd' ⟨x, rfl⟩
  rw [hZ, RightLeibnizIdeal.bot_toSubmodule, Submodule.mem_bot] at hx
  exact hx

end BracketRelations

/-! ### 4. Intersection characterization: counterexample and sharp repair -/

section IntersectionCharacterization

/-- Forward inclusion `Γ^Lie(L) ≤ QDer^Lie(L) ⊓ QΓ^Lie(L)`. -/
theorem lieCentroidSubmodule_le_quasiLieDeriv_inf_quasiLieCentroid (R : Type u) (L : Type v)
    [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L] :
    lieCentroidSubmodule R L ≤ quasiLieDerivSubmodule R L ⊓ quasiLieCentroidSubmodule R L :=
  le_inf (lieCentroidSubmodule_le_quasiLieDerivSubmodule R L)
    (lieCentroidSubmodule_le_quasiLieCentroidSubmodule R L)

/-- On `SqLeibniz2D K 1`, the map `mat 0 0 0 1` lies in the quasi-$\mathsf{Lie}$-centroid. -/
theorem sqLeibniz2D_counterexample_mem_quasiLieCentroid (K : Type u) [Field K] :
    SqLeibniz2D.mat (lam := (1 : K)) 0 0 0 1 ∈
      quasiLieCentroidSubmodule K (SqLeibniz2D K 1) := by
  intro x y
  ext <;> simp

/-- On `SqLeibniz2D K 1`, the map `mat 0 0 0 1` is a quasi-$\mathsf{Lie}$-derivation witnessed by
`2 • LinearMap.id`. -/
theorem sqLeibniz2D_counterexample_mem_quasiLieDeriv (K : Type u) [Field K] :
    SqLeibniz2D.mat (lam := (1 : K)) 0 0 0 1 ∈
      quasiLieDerivSubmodule K (SqLeibniz2D K 1) := by
  refine ⟨(2 : K) • LinearMap.id, fun x y ↦ ?_⟩
  ext <;> simp; ring

/-- Whenever `(2 : K) ≠ 0`, `SqLeibniz2D.mat 0 0 0 1` on `SqLeibniz2D K 1` is not in
`Γ^Lie`. -/
theorem sqLeibniz2D_counterexample_not_mem_lieCentroid (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    SqLeibniz2D.mat (lam := (1 : K)) 0 0 0 1 ∉ lieCentroidSubmodule K (SqLeibniz2D K 1) := by
  intro hd
  have h := congrArg SqLeibniz2D.fst ((hd ⟨0, 1⟩ ⟨0, 1⟩).1)
  simp at h
  exact h2 h.symm

/-- For any field `K` with `(2 : K) ≠ 0`, `QDer^Lie ⊓ QΓ^Lie ≤ Γ^Lie` fails on `SqLeibniz2D K 1`. -/
theorem not_quasiLieDeriv_inf_quasiLieCentroid_le_lieCentroid_on_sqLeibniz2D
    (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ (quasiLieDerivSubmodule K (SqLeibniz2D K 1) ⊓
        quasiLieCentroidSubmodule K (SqLeibniz2D K 1) ≤
          lieCentroidSubmodule K (SqLeibniz2D K 1)) := by
  intro hle
  exact sqLeibniz2D_counterexample_not_mem_lieCentroid K h2
    (hle ⟨sqLeibniz2D_counterexample_mem_quasiLieDeriv K,
      sqLeibniz2D_counterexample_mem_quasiLieCentroid K⟩)

/-- Disproof of the universal reverse inclusion `QDer^Lie ⊓ QΓ^Lie ≤ Γ^Lie`. -/
theorem not_forall_quasiLieDeriv_inf_quasiLieCentroid_le_lieCentroid :
    ¬ (∀ (K : Type) [Field K] (L : Type) [RightLeibnizRing L] [RightLeibnizAlgebra K L],
      quasiLieDerivSubmodule K L ⊓ quasiLieCentroidSubmodule K L ≤ lieCentroidSubmodule K L) := by
  intro h
  exact not_quasiLieDeriv_inf_quasiLieCentroid_le_lieCentroid_on_sqLeibniz2D ℚ two_ne_zero
    (h ℚ (SqLeibniz2D ℚ 1))

/-- Sharp characterization of $\Gamma^{\mathsf{Lie}}$ when `(2 : K) ≠ 0`: `d ∈ Γ^Lie(L)` iff
`d ∈ QΓ^Lie(L)` and there exists `f'` witnessing `d ∈ QDer^Lie(L)` that agrees with `2 • d` on
$\gamma_2^{\mathsf{Lie}}(L)$. -/
theorem mem_lieCentroidSubmodule_iff_quasiLieCentroid_and_exists_agree
    {K : Type u} {L : Type v} [Field K] [RightLeibnizRing L] [RightLeibnizAlgebra K L]
    (h2 : (2 : K) ≠ 0) {d : Module.End K L} :
    d ∈ lieCentroidSubmodule K L ↔
      d ∈ quasiLieCentroidSubmodule K L ∧
        ∃ f' : Module.End K L,
          (∀ x y : L, lieBracket (d x) y + lieBracket x (d y) = f' (lieBracket x y)) ∧
          ∀ x ∈ lowerLieCentralSeries K L ⊤ 2, f' x = (2 : K) • d x := by
  refine ⟨fun hd ↦ ⟨lieCentroidSubmodule_le_quasiLieCentroidSubmodule K L hd, (2 : K) • d,
    fun x y ↦ by rw [LinearMap.smul_apply, ← (hd x y).1, ← (hd x y).2, two_smul],
    fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨hq, f', hf', hagree⟩
  rw [Subalgebra.mem_toSubmodule, mem_lieCentroidSubalgebra_iff, isLieCentroid_iff_left]
  intro x y
  have hmem := lieBracket_mem_lowerLieCentralSeries_two K L x y
  have hsum := hf' x y
  rw [← hq x y, ← two_smul K (lieBracket (d x) y), hagree (lieBracket x y) hmem] at hsum
  exact (smul_right_inj h2).mp hsum.symm

/-- Equivalent explicit characterization of $\Gamma^{\mathsf{Lie}}$ when `(2 : K) ≠ 0`:
`d ∈ Γ^Lie(L)` iff `d ∈ QΓ^Lie(L)` and `[d x, y]_Lie + [x, d y]_Lie = 2 • d [x, y]_Lie`. -/
theorem mem_lieCentroidSubmodule_iff_quasiLieCentroid_and_two_smul
    {K : Type u} {L : Type v} [Field K] [RightLeibnizRing L] [RightLeibnizAlgebra K L]
    (h2 : (2 : K) ≠ 0) {d : Module.End K L} :
    d ∈ lieCentroidSubmodule K L ↔
      d ∈ quasiLieCentroidSubmodule K L ∧
        ∀ x y : L, lieBracket (d x) y + lieBracket x (d y) = (2 : K) • d (lieBracket x y) := by
  rw [mem_lieCentroidSubmodule_iff_quasiLieCentroid_and_exists_agree h2]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨(2 : K) • d, h, fun _ _ ↦ rfl⟩⟩
  rintro ⟨f', hf', hagree⟩ x y
  rw [hf' x y, hagree (lieBracket x y) (lieBracket_mem_lowerLieCentralSeries_two K L x y)]

end IntersectionCharacterization

/-! ### 5. Direct-sum decompositions for complementary two-sided ideals -/

section DirectSumDecomposition

noncomputable section

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

@[simp, norm_cast] theorem coe_lieBracket_ideal (I : RightLeibnizIdeal R L) (x y : I) :
    ((lieBracket x y : I) : L) = lieBracket (x : L) (y : L) :=
  rfl

section ComplementaryIdeals

variable {M N : RightLeibnizIdeal R L} (hMN : IsCompl M.toSubmodule N.toSubmodule)

include hMN in
/-- If `M` and `N` are complementary two-sided ideals, cross brackets `⁅m, n⁆` vanish. -/
theorem lie_eq_zero_of_isCompl {m n : L} (hm : m ∈ M) (hn : n ∈ N) : ⁅m, n⁆ = 0 := by
  have hmN : ⁅m, n⁆ ∈ M.toSubmodule ⊓ N.toSubmodule :=
    ⟨M.lie_mem_left hm n, N.lie_mem_right hn m⟩
  rwa [hMN.disjoint.eq_bot, Submodule.mem_bot] at hmN

include hMN in
/-- If `M` and `N` are complementary two-sided ideals, reverse cross brackets `⁅n, m⁆` vanish. -/
theorem lie_eq_zero_of_isCompl_symm {m n : L} (hm : m ∈ M) (hn : n ∈ N) : ⁅n, m⁆ = 0 :=
  lie_eq_zero_of_isCompl hMN.symm hn hm

include hMN in
/-- If `M` and `N` are complementary two-sided ideals, symmetrized cross brackets vanish. -/
theorem lieBracket_eq_zero_of_isCompl {m n : L} (hm : m ∈ M) (hn : n ∈ N) :
    lieBracket m n = 0 := by
  rw [lieBracket_def, lie_eq_zero_of_isCompl hMN hm hn, lie_eq_zero_of_isCompl_symm hMN hm hn,
    add_zero]

include hMN in
/-- Symmetric version of `lieBracket_eq_zero_of_isCompl`. -/
theorem lieBracket_eq_zero_of_isCompl_symm {m n : L} (hm : m ∈ M) (hn : n ∈ N) :
    lieBracket n m = 0 := by
  rw [lieBracket_comm]
  exact lieBracket_eq_zero_of_isCompl hMN hm hn

/-- Left projection `L →ₗ[R] M` along `N`. -/
def projLeft : L →ₗ[R] M where
  toFun x := ⟨(M.toSubmodule.projectionOnto N.toSubmodule hMN x).1,
    (M.toSubmodule.projectionOnto N.toSubmodule hMN x).2⟩
  map_add' x y := Subtype.ext <| by
    change ((M.toSubmodule.projectionOnto N.toSubmodule hMN (x + y) : ↥M.toSubmodule) : L) =
      ((M.toSubmodule.projectionOnto N.toSubmodule hMN x : ↥M.toSubmodule) : L) +
      ((M.toSubmodule.projectionOnto N.toSubmodule hMN y : ↥M.toSubmodule) : L)
    rw [map_add, Submodule.coe_add]
  map_smul' r x := Subtype.ext <| by
    change ((M.toSubmodule.projectionOnto N.toSubmodule hMN (r • x) : ↥M.toSubmodule) : L) =
      r • ((M.toSubmodule.projectionOnto N.toSubmodule hMN x : ↥M.toSubmodule) : L)
    rw [map_smul]
    rfl

/-- Right projection `L →ₗ[R] N` along `M`. -/
def projRight : L →ₗ[R] N :=
  projLeft hMN.symm

include hMN in
theorem projLeft_add_projRight (x : L) :
    (projLeft hMN x : L) + (projRight hMN x : L) = x :=
  Submodule.projection_add_projection_eq_self hMN x

include hMN in
theorem projLeft_coe_left (m : M) : projLeft hMN (m : L) = m :=
  Subtype.ext <| congrArg Subtype.val <|
    Submodule.projectionOnto_apply_left hMN (⟨m.1, m.2⟩ : ↥M.toSubmodule)

include hMN in
theorem projLeft_coe_right (n : N) : projLeft hMN (n : L) = 0 :=
  Subtype.ext <| congrArg Subtype.val <|
    Submodule.projectionOnto_apply_right hMN (⟨n.1, n.2⟩ : ↥N.toSubmodule)

include hMN in
theorem projRight_coe_left (m : M) : projRight hMN (m : L) = 0 :=
  projLeft_coe_right hMN.symm m

include hMN in
theorem projRight_coe_right (n : N) : projRight hMN (n : L) = n :=
  projLeft_coe_left hMN.symm n

include hMN in
theorem lieBracket_decomp (x y : L) :
    lieBracket x y =
      (lieBracket (projLeft hMN x) (projLeft hMN y) : L) +
        (lieBracket (projRight hMN x) (projRight hMN y) : L) := by
  have hx := (projLeft_add_projRight hMN x).symm
  have hy := (projLeft_add_projRight hMN y).symm
  conv_lhs => rw [hx, hy]
  simp only [add_lieBracket, lieBracket_add]
  rw [lieBracket_eq_zero_of_isCompl hMN (projLeft hMN x).2 (projRight hMN y).2,
    lieBracket_eq_zero_of_isCompl_symm hMN (projLeft hMN y).2 (projRight hMN x).2]
  simp

include hMN in
theorem projLeft_lieBracket (x y : L) :
    projLeft hMN (lieBracket x y) = lieBracket (projLeft hMN x) (projLeft hMN y) := by
  rw [lieBracket_decomp hMN x y, map_add,
    ← coe_lieBracket_ideal M (projLeft hMN x) (projLeft hMN y),
    ← coe_lieBracket_ideal N (projRight hMN x) (projRight hMN y),
    projLeft_coe_left hMN (lieBracket (projLeft hMN x) (projLeft hMN y)),
    projLeft_coe_right hMN (lieBracket (projRight hMN x) (projRight hMN y)), add_zero]

include hMN in
theorem projRight_lieBracket (x y : L) :
    projRight hMN (lieBracket x y) = lieBracket (projRight hMN x) (projRight hMN y) := by
  rw [lieBracket_decomp hMN x y, map_add,
    ← coe_lieBracket_ideal M (projLeft hMN x) (projLeft hMN y),
    ← coe_lieBracket_ideal N (projRight hMN x) (projRight hMN y),
    projRight_coe_left hMN (lieBracket (projLeft hMN x) (projLeft hMN y)),
    projRight_coe_right hMN (lieBracket (projRight hMN x) (projRight hMN y)), zero_add]

include hMN in
/-- Part (i): `Z^Lie(L) = Z^Lie(M) ⊔ Z^Lie(N)` inside `L`. -/
theorem lieCenter_eq_sup_of_isCompl :
    (lieCenter R L).toSubmodule =
      (lieCenter R M).toSubmodule.map M.toSubmodule.subtype ⊔
        (lieCenter R N).toSubmodule.map N.toSubmodule.subtype := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro z hz
    rw [RightLeibnizIdeal.mem_toSubmodule, mem_lieCenter_iff] at hz
    have hm : projLeft hMN z ∈ lieCenter R M := fun m' ↦ by
      apply Subtype.ext
      have hzm' := hz (m' : L)
      rw [← projLeft_add_projRight hMN z, lieBracket_add,
        lieBracket_eq_zero_of_isCompl hMN m'.2 (projRight hMN z).2, add_zero] at hzm'
      exact hzm'
    have hn : projRight hMN z ∈ lieCenter R N := fun n' ↦ by
      apply Subtype.ext
      have hzn' := hz (n' : L)
      rw [← projLeft_add_projRight hMN z, lieBracket_add,
        lieBracket_eq_zero_of_isCompl_symm hMN (projLeft hMN z).2 n'.2, zero_add] at hzn'
      exact hzn'
    rw [← projLeft_add_projRight hMN z]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hm) (Submodule.mem_map_of_mem hn)
  · rintro _ ⟨m, hm, rfl⟩
    rw [RightLeibnizIdeal.mem_toSubmodule, mem_lieCenter_iff]
    intro x
    simp only [Submodule.coe_subtype]
    rw [← projLeft_add_projRight hMN x, add_lieBracket,
      lieBracket_eq_zero_of_isCompl_symm hMN m.2 (projRight hMN x).2, add_zero]
    exact congrArg Subtype.val (hm (projLeft hMN x))
  · rintro _ ⟨n, hn, rfl⟩
    rw [RightLeibnizIdeal.mem_toSubmodule, mem_lieCenter_iff]
    intro x
    simp only [Submodule.coe_subtype]
    rw [← projLeft_add_projRight hMN x, add_lieBracket,
      lieBracket_eq_zero_of_isCompl hMN (projLeft hMN x).2 n.2, zero_add]
    exact congrArg Subtype.val (hn (projRight hMN x))

include hMN in
/-- Part (i) disjointness: `Z^Lie(M)` and `Z^Lie(N)` are disjoint in `L`. -/
theorem disjoint_lieCenter_map_of_isCompl :
    Disjoint ((lieCenter R M).toSubmodule.map M.toSubmodule.subtype)
      ((lieCenter R N).toSubmodule.map N.toSubmodule.subtype) := by
  refine Disjoint.mono ?_ ?_ hMN.disjoint
  · rintro _ ⟨m, _, rfl⟩; exact m.2
  · rintro _ ⟨n, _, rfl⟩; exact n.2

include hMN in
/-- When `Z^Lie(L) = ⊥`, the left factor `M` has `Z^Lie(M) = ⊥`. -/
theorem lieCenter_left_eq_bot_of_lieCenter_eq_bot (hZ : lieCenter R L = ⊥) :
    lieCenter R M = ⊥ := by
  rw [← RightLeibnizIdeal.toSubmodule_inj, RightLeibnizIdeal.bot_toSubmodule, eq_bot_iff]
  intro m hm
  have hmL : (m : L) ∈ (lieCenter R L).toSubmodule := by
    rw [lieCenter_eq_sup_of_isCompl hMN]
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hm)
  rw [hZ, RightLeibnizIdeal.bot_toSubmodule, Submodule.mem_bot] at hmL
  exact Subtype.ext hmL

include hMN in
/-- When `Z^Lie(L) = ⊥`, the right factor `N` has `Z^Lie(N) = ⊥`. -/
theorem lieCenter_right_eq_bot_of_lieCenter_eq_bot (hZ : lieCenter R L = ⊥) :
    lieCenter R N = ⊥ :=
  lieCenter_left_eq_bot_of_lieCenter_eq_bot hMN.symm hZ

/-! #### Invariance of complementary ideals under derivations and centroids -/

include hMN in
/-- Every generalised $\mathsf{Lie}$-derivation leaves `M` invariant when `Z^Lie(L) = ⊥`. -/
theorem map_mem_left_of_mem_genLieDeriv (hZ : lieCenter R L = ⊥) {d : Module.End R L}
    (hd : d ∈ genLieDerivSubmodule R L) {m : L} (hm : m ∈ M) : d m ∈ M := by
  obtain ⟨_, f'', hf''⟩ := hd
  have hZN : lieCenter R N = ⊥ := lieCenter_right_eq_bot_of_lieCenter_eq_bot hMN hZ
  have hprojN : projRight hMN (d m) = 0 := by
    have hmem : projRight hMN (d m) ∈ lieCenter R N := fun n ↦ by
      apply Subtype.ext
      have hid := hf'' m (n : L)
      rw [lieBracket_eq_zero_of_isCompl hMN hm n.2, map_zero, ← projLeft_add_projRight hMN (d m),
        add_lieBracket, lieBracket_eq_zero_of_isCompl hMN (projLeft hMN (d m)).2 n.2,
        zero_add] at hid
      have hcomm : lieBracket (projRight hMN (d m) : L) (n : L) = -lieBracket m (f'' (n : L)) :=
        eq_neg_of_add_eq_zero_left hid
      have hm_ideal : -lieBracket m (f'' (n : L)) ∈ M.toSubmodule :=
        M.toSubmodule.neg_mem (M.toSubmodule.add_mem (M.lie_mem_left hm _) (M.lie_mem_right hm _))
      have hn_ideal : lieBracket (projRight hMN (d m) : L) (n : L) ∈ N.toSubmodule :=
        N.toSubmodule.add_mem (N.lie_mem_left (projRight hMN (d m)).2 _)
          (N.lie_mem_right (projRight hMN (d m)).2 _)
      have hbot : lieBracket (projRight hMN (d m) : L) (n : L) ∈ M.toSubmodule ⊓ N.toSubmodule :=
        ⟨hcomm ▸ hm_ideal, hn_ideal⟩
      rw [hMN.disjoint.eq_bot, Submodule.mem_bot] at hbot
      simpa [lieBracket_comm] using hbot
    rw [hZN, RightLeibnizIdeal.mem_bot] at hmem
    exact hmem
  have hdecomp := projLeft_add_projRight hMN (d m)
  rw [hprojN, ZeroMemClass.coe_zero, add_zero] at hdecomp
  rw [← hdecomp]
  exact (projLeft hMN (d m)).2

include hMN in
/-- Every generalised $\mathsf{Lie}$-derivation leaves `N` invariant when `Z^Lie(L) = ⊥`. -/
theorem map_mem_right_of_mem_genLieDeriv (hZ : lieCenter R L = ⊥) {d : Module.End R L}
    (hd : d ∈ genLieDerivSubmodule R L) {n : L} (hn : n ∈ N) : d n ∈ N :=
  map_mem_left_of_mem_genLieDeriv hMN.symm hZ hd hn

include hMN in
/-- Every $\mathsf{Lie}$-derivation leaves `M` invariant when `Z^Lie(L) = ⊥`. -/
theorem map_mem_left_of_mem_lieDeriv (hZ : lieCenter R L = ⊥) {d : Module.End R L}
    (hd : d ∈ lieDerivSubmodule R L) {m : L} (hm : m ∈ M) : d m ∈ M :=
  map_mem_left_of_mem_genLieDeriv hMN hZ
    (quasiLieDerivSubmodule_le_genLieDerivSubmodule R L
      (lieDerivSubmodule_le_quasiLieDerivSubmodule R L hd)) hm

include hMN in
/-- Every $\mathsf{Lie}$-derivation leaves `N` invariant when `Z^Lie(L) = ⊥`. -/
theorem map_mem_right_of_mem_lieDeriv (hZ : lieCenter R L = ⊥) {d : Module.End R L}
    (hd : d ∈ lieDerivSubmodule R L) {n : L} (hn : n ∈ N) : d n ∈ N :=
  map_mem_left_of_mem_lieDeriv hMN.symm hZ hd hn

include hMN in
/-- Every quasi-$\mathsf{Lie}$-derivation leaves `M` invariant when `Z^Lie(L) = ⊥`. -/
theorem map_mem_left_of_mem_quasiLieDeriv (hZ : lieCenter R L = ⊥) {d : Module.End R L}
    (hd : d ∈ quasiLieDerivSubmodule R L) {m : L} (hm : m ∈ M) : d m ∈ M :=
  map_mem_left_of_mem_genLieDeriv hMN hZ
    (quasiLieDerivSubmodule_le_genLieDerivSubmodule R L hd) hm

include hMN in
/-- Every quasi-$\mathsf{Lie}$-derivation leaves `N` invariant when `Z^Lie(L) = ⊥`. -/
theorem map_mem_right_of_mem_quasiLieDeriv (hZ : lieCenter R L = ⊥) {d : Module.End R L}
    (hd : d ∈ quasiLieDerivSubmodule R L) {n : L} (hn : n ∈ N) : d n ∈ N :=
  map_mem_left_of_mem_quasiLieDeriv hMN.symm hZ hd hn

include hMN in
/-- Every quasi-$\mathsf{Lie}$-centroid map leaves `M` invariant when `Z^Lie(L) = ⊥`. -/
theorem map_mem_left_of_mem_quasiLieCentroid (hZ : lieCenter R L = ⊥) {d : Module.End R L}
    (hd : d ∈ quasiLieCentroidSubmodule R L) {m : L} (hm : m ∈ M) : d m ∈ M :=
  map_mem_left_of_mem_genLieDeriv hMN hZ
    (quasiLieCentroidSubmodule_le_genLieDerivSubmodule R L hd) hm

include hMN in
/-- Every quasi-$\mathsf{Lie}$-centroid map leaves `N` invariant when `Z^Lie(L) = ⊥`. -/
theorem map_mem_right_of_mem_quasiLieCentroid (hZ : lieCenter R L = ⊥) {d : Module.End R L}
    (hd : d ∈ quasiLieCentroidSubmodule R L) {n : L} (hn : n ∈ N) : d n ∈ N :=
  map_mem_left_of_mem_quasiLieCentroid hMN.symm hZ hd hn

include hMN in
/-- Every $\mathsf{Lie}$-centroid map leaves `M` invariant when `Z^Lie(L) = ⊥`. -/
theorem map_mem_left_of_mem_lieCentroid (hZ : lieCenter R L = ⊥) {d : Module.End R L}
    (hd : d ∈ lieCentroidSubmodule R L) {m : L} (hm : m ∈ M) : d m ∈ M :=
  map_mem_left_of_mem_quasiLieCentroid hMN hZ
    (lieCentroidSubmodule_le_quasiLieCentroidSubmodule R L hd) hm

include hMN in
/-- Every $\mathsf{Lie}$-centroid map leaves `N` invariant when `Z^Lie(L) = ⊥`. -/
theorem map_mem_right_of_mem_lieCentroid (hZ : lieCenter R L = ⊥) {d : Module.End R L}
    (hd : d ∈ lieCentroidSubmodule R L) {n : L} (hn : n ∈ N) : d n ∈ N :=
  map_mem_left_of_mem_lieCentroid hMN.symm hZ hd hn

/-! #### Restriction and direct-sum assembly helpers -/

/-- Restrict an endomorphism preserving an ideal `I` to `Module.End R I`. -/
def restrictIdealEnd (I : RightLeibnizIdeal R L) (d : Module.End R L) (hd : ∀ x ∈ I, d x ∈ I) :
    Module.End R I where
  toFun x := ⟨d x.1, hd x.1 x.2⟩
  map_add' _ _ := Subtype.ext (d.map_add _ _)
  map_smul' _ _ := Subtype.ext (d.map_smul _ _)

@[simp] theorem restrictIdealEnd_apply (I : RightLeibnizIdeal R L) (d : Module.End R L)
    (hd : ∀ x ∈ I, d x ∈ I) (x : I) :
    ((restrictIdealEnd I d hd x : I) : L) = d (x : L) :=
  rfl

/-- Assemble a pair of endomorphisms `(d₁, d₂)` on complementary ideals `M`, `N` into an
endomorphism on `L`. -/
def combineIdealEnd (d₁ : Module.End R M) (d₂ : Module.End R N) : Module.End R L :=
  M.toSubmodule.subtype.comp (d₁.comp (projLeft hMN)) +
    N.toSubmodule.subtype.comp (d₂.comp (projRight hMN))

@[simp] theorem combineIdealEnd_apply (d₁ : Module.End R M) (d₂ : Module.End R N) (x : L) :
    combineIdealEnd hMN d₁ d₂ x = (d₁ (projLeft hMN x) : L) + (d₂ (projRight hMN x) : L) :=
  rfl

include hMN in
theorem combineIdealEnd_coe_left (d₁ : Module.End R M) (d₂ : Module.End R N) (m : M) :
    combineIdealEnd hMN d₁ d₂ (m : L) = (d₁ m : L) := by
  simp [projLeft_coe_left, projRight_coe_left]

include hMN in
theorem combineIdealEnd_coe_right (d₁ : Module.End R M) (d₂ : Module.End R N) (n : N) :
    combineIdealEnd hMN d₁ d₂ (n : L) = (d₂ n : L) := by
  simp [projLeft_coe_right, projRight_coe_right]

include hMN in
theorem combineIdealEnd_restrict (d : Module.End R L)
    (hM : ∀ m ∈ M, d m ∈ M) (hN : ∀ n ∈ N, d n ∈ N) :
    combineIdealEnd hMN (restrictIdealEnd M d hM) (restrictIdealEnd N d hN) = d := by
  ext x
  simp only [combineIdealEnd_apply, restrictIdealEnd_apply, ← map_add,
    projLeft_add_projRight hMN x]

include hMN in
theorem restrictIdealEnd_left_combineIdealEnd (d₁ : Module.End R M) (d₂ : Module.End R N) :
    restrictIdealEnd M (combineIdealEnd hMN d₁ d₂)
      (fun m hm ↦ by
        rw [combineIdealEnd_coe_left hMN d₁ d₂ ⟨m, hm⟩]
        exact (d₁ ⟨m, hm⟩).2) = d₁ := by
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  exact combineIdealEnd_coe_left hMN d₁ d₂ m

include hMN in
theorem restrictIdealEnd_right_combineIdealEnd (d₁ : Module.End R M) (d₂ : Module.End R N) :
    restrictIdealEnd N (combineIdealEnd hMN d₁ d₂)
      (fun n hn ↦ by
        rw [combineIdealEnd_coe_right hMN d₁ d₂ ⟨n, hn⟩]
        exact (d₂ ⟨n, hn⟩).2) = d₂ := by
  apply LinearMap.ext
  intro n
  apply Subtype.ext
  exact combineIdealEnd_coe_right hMN d₁ d₂ n

include hMN in
private theorem lieBracket_combineIdealEnd_left (d₁ : Module.End R M) (d₂ : Module.End R N)
    (x y : L) :
    lieBracket (combineIdealEnd hMN d₁ d₂ x) y =
      (lieBracket (d₁ (projLeft hMN x)) (projLeft hMN y) : L) +
        (lieBracket (d₂ (projRight hMN x)) (projRight hMN y) : L) := by
  rw [combineIdealEnd_apply]
  conv_lhs => rw [← projLeft_add_projRight hMN y]
  simp only [add_lieBracket, lieBracket_add,
    lieBracket_eq_zero_of_isCompl hMN (d₁ (projLeft hMN x)).2 (projRight hMN y).2,
    lieBracket_eq_zero_of_isCompl_symm hMN (projLeft hMN y).2 (d₂ (projRight hMN x)).2,
    add_zero, zero_add]

include hMN in
private theorem lieBracket_combineIdealEnd_right (d₁ : Module.End R M) (d₂ : Module.End R N)
    (x y : L) :
    lieBracket x (combineIdealEnd hMN d₁ d₂ y) =
      (lieBracket (projLeft hMN x) (d₁ (projLeft hMN y)) : L) +
        (lieBracket (projRight hMN x) (d₂ (projRight hMN y)) : L) := by
  rw [combineIdealEnd_apply]
  conv_lhs => rw [← projLeft_add_projRight hMN x]
  simp only [add_lieBracket, lieBracket_add,
    lieBracket_eq_zero_of_isCompl hMN (projLeft hMN x).2 (d₂ (projRight hMN y)).2,
    lieBracket_eq_zero_of_isCompl_symm hMN (d₁ (projLeft hMN y)).2 (projRight hMN x).2,
    add_zero, zero_add]

include hMN in
private theorem combineIdealEnd_lieBracket (d₁ : Module.End R M) (d₂ : Module.End R N) (x y : L) :
    combineIdealEnd hMN d₁ d₂ (lieBracket x y) =
      (d₁ (lieBracket (projLeft hMN x) (projLeft hMN y)) : L) +
        (d₂ (lieBracket (projRight hMN x) (projRight hMN y)) : L) := by
  simp only [combineIdealEnd_apply, projLeft_lieBracket, projRight_lieBracket]

include hMN in
theorem restrictIdealEnd_left_genLieDeriv {d : Module.End R L}
    (hd : d ∈ genLieDerivSubmodule R L) (hM : ∀ m ∈ M, d m ∈ M) :
    restrictIdealEnd M d hM ∈ genLieDerivSubmodule R M := by
  obtain ⟨f', f'', hf⟩ := hd
  refine ⟨projLeft hMN ∘ₗ f' ∘ₗ M.toSubmodule.subtype,
    projLeft hMN ∘ₗ f'' ∘ₗ M.toSubmodule.subtype, fun x y ↦ Subtype.ext ?_⟩
  have hid := hf (x : L) (y : L)
  have hsplit : lieBracket (x : L) (f'' (y : L)) =
      lieBracket (x : L) ((projLeft hMN (f'' (y : L)) : M) : L) := by
    conv_lhs => rw [← projLeft_add_projRight hMN (f'' (y : L))]
    rw [lieBracket_add, lieBracket_eq_zero_of_isCompl hMN x.2 (projRight hMN (f'' (y : L))).2,
      add_zero]
  rw [hsplit] at hid
  have hlhs_mem : lieBracket (d (x : L)) (y : L) +
      lieBracket (x : L) ((projLeft hMN (f'' (y : L)) : M) : L) ∈ M :=
    M.toSubmodule.add_mem
      (M.toSubmodule.add_mem (M.lie_mem_left (hM x.1 x.2) _) (M.lie_mem_right (hM x.1 x.2) _))
      (M.toSubmodule.add_mem (M.lie_mem_left x.2 _) (M.lie_mem_right x.2 _))
  have hproj := congrArg (fun z : L ↦ (projLeft hMN z : L)) hid
  rw [congrArg Subtype.val (projLeft_coe_left hMN ⟨_, hlhs_mem⟩)] at hproj
  change lieBracket (d (x : L)) (y : L) +
      lieBracket (x : L) ((projLeft hMN (f'' (y : L)) : M) : L) =
    (projLeft hMN (f' (lieBracket (x : L) (y : L))) : L)
  exact hproj

include hMN in
theorem restrictIdealEnd_left_quasiLieDeriv {d : Module.End R L}
    (hd : d ∈ quasiLieDerivSubmodule R L) (hM : ∀ m ∈ M, d m ∈ M) :
    restrictIdealEnd M d hM ∈ quasiLieDerivSubmodule R M := by
  obtain ⟨f', hf⟩ := hd
  refine ⟨projLeft hMN ∘ₗ f' ∘ₗ M.toSubmodule.subtype, fun x y ↦ Subtype.ext ?_⟩
  have hlhs_mem : lieBracket (d (x : L)) (y : L) + lieBracket (x : L) (d (y : L)) ∈ M :=
    M.toSubmodule.add_mem
      (M.toSubmodule.add_mem (M.lie_mem_left (hM x.1 x.2) _) (M.lie_mem_right (hM x.1 x.2) _))
      (M.toSubmodule.add_mem (M.lie_mem_left x.2 _) (M.lie_mem_right x.2 _))
  have hproj := congrArg (fun z : L ↦ (projLeft hMN z : L)) (hf (x : L) (y : L))
  rw [congrArg Subtype.val (projLeft_coe_left hMN ⟨_, hlhs_mem⟩)] at hproj
  change lieBracket (d (x : L)) (y : L) + lieBracket (x : L) (d (y : L)) =
    (projLeft hMN (f' (lieBracket (x : L) (y : L))) : L)
  exact hproj

theorem restrictIdealEnd_left_lieDeriv {d : Module.End R L}
    (hd : d ∈ lieDerivSubmodule R L) (hM : ∀ m ∈ M, d m ∈ M) :
    restrictIdealEnd M d hM ∈ lieDerivSubmodule R M := fun x y ↦
  Subtype.ext (hd (x : L) (y : L))

theorem restrictIdealEnd_left_quasiLieCentroid {d : Module.End R L}
    (hd : d ∈ quasiLieCentroidSubmodule R L) (hM : ∀ m ∈ M, d m ∈ M) :
    restrictIdealEnd M d hM ∈ quasiLieCentroidSubmodule R M := fun x y ↦
  Subtype.ext (hd (x : L) (y : L))

theorem restrictIdealEnd_left_lieCentroid {d : Module.End R L}
    (hd : d ∈ lieCentroidSubmodule R L) (hM : ∀ m ∈ M, d m ∈ M) :
    restrictIdealEnd M d hM ∈ lieCentroidSubmodule R M := fun x y ↦
  ⟨Subtype.ext (hd (x : L) (y : L)).1, Subtype.ext (hd (x : L) (y : L)).2⟩

include hMN in
theorem combineIdealEnd_genLieDeriv {d₁ : Module.End R M} {d₂ : Module.End R N}
    (hd₁ : d₁ ∈ genLieDerivSubmodule R M) (hd₂ : d₂ ∈ genLieDerivSubmodule R N) :
    combineIdealEnd hMN d₁ d₂ ∈ genLieDerivSubmodule R L := by
  obtain ⟨f₁', f₁'', h₁⟩ := hd₁
  obtain ⟨f₂', f₂'', h₂⟩ := hd₂
  refine ⟨combineIdealEnd hMN f₁' f₂', combineIdealEnd hMN f₁'' f₂'', fun x y ↦ ?_⟩
  rw [lieBracket_combineIdealEnd_left, lieBracket_combineIdealEnd_right, combineIdealEnd_lieBracket]
  have ha := congrArg Subtype.val (h₁ (projLeft hMN x) (projLeft hMN y))
  have hb := congrArg Subtype.val (h₂ (projRight hMN x) (projRight hMN y))
  change (lieBracket (d₁ (projLeft hMN x)) (projLeft hMN y) : L) +
      (lieBracket (projLeft hMN x) (f₁'' (projLeft hMN y)) : L) =
    (f₁' (lieBracket (projLeft hMN x) (projLeft hMN y)) : L) at ha
  change (lieBracket (d₂ (projRight hMN x)) (projRight hMN y) : L) +
      (lieBracket (projRight hMN x) (f₂'' (projRight hMN y)) : L) =
    (f₂' (lieBracket (projRight hMN x) (projRight hMN y)) : L) at hb
  rw [← ha, ← hb]
  abel

include hMN in
theorem combineIdealEnd_quasiLieDeriv {d₁ : Module.End R M} {d₂ : Module.End R N}
    (hd₁ : d₁ ∈ quasiLieDerivSubmodule R M) (hd₂ : d₂ ∈ quasiLieDerivSubmodule R N) :
    combineIdealEnd hMN d₁ d₂ ∈ quasiLieDerivSubmodule R L := by
  obtain ⟨f₁', h₁⟩ := hd₁
  obtain ⟨f₂', h₂⟩ := hd₂
  refine ⟨combineIdealEnd hMN f₁' f₂', fun x y ↦ ?_⟩
  rw [lieBracket_combineIdealEnd_left, lieBracket_combineIdealEnd_right, combineIdealEnd_lieBracket]
  have ha := congrArg Subtype.val (h₁ (projLeft hMN x) (projLeft hMN y))
  have hb := congrArg Subtype.val (h₂ (projRight hMN x) (projRight hMN y))
  change (lieBracket (d₁ (projLeft hMN x)) (projLeft hMN y) : L) +
      (lieBracket (projLeft hMN x) (d₁ (projLeft hMN y)) : L) =
    (f₁' (lieBracket (projLeft hMN x) (projLeft hMN y)) : L) at ha
  change (lieBracket (d₂ (projRight hMN x)) (projRight hMN y) : L) +
      (lieBracket (projRight hMN x) (d₂ (projRight hMN y)) : L) =
    (f₂' (lieBracket (projRight hMN x) (projRight hMN y)) : L) at hb
  rw [← ha, ← hb]
  abel

include hMN in
theorem combineIdealEnd_lieDeriv {d₁ : Module.End R M} {d₂ : Module.End R N}
    (hd₁ : d₁ ∈ lieDerivSubmodule R M) (hd₂ : d₂ ∈ lieDerivSubmodule R N) :
    combineIdealEnd hMN d₁ d₂ ∈ lieDerivSubmodule R L := fun x y ↦ by
  rw [combineIdealEnd_lieBracket, lieBracket_combineIdealEnd_left, lieBracket_combineIdealEnd_right]
  have ha := congrArg Subtype.val (hd₁ (projLeft hMN x) (projLeft hMN y))
  have hb := congrArg Subtype.val (hd₂ (projRight hMN x) (projRight hMN y))
  change (d₁ (lieBracket (projLeft hMN x) (projLeft hMN y)) : L) =
    (lieBracket (d₁ (projLeft hMN x)) (projLeft hMN y) : L) +
      (lieBracket (projLeft hMN x) (d₁ (projLeft hMN y)) : L) at ha
  change (d₂ (lieBracket (projRight hMN x) (projRight hMN y)) : L) =
    (lieBracket (d₂ (projRight hMN x)) (projRight hMN y) : L) +
      (lieBracket (projRight hMN x) (d₂ (projRight hMN y)) : L) at hb
  rw [ha, hb]
  abel

include hMN in
theorem combineIdealEnd_quasiLieCentroid {d₁ : Module.End R M} {d₂ : Module.End R N}
    (hd₁ : d₁ ∈ quasiLieCentroidSubmodule R M) (hd₂ : d₂ ∈ quasiLieCentroidSubmodule R N) :
    combineIdealEnd hMN d₁ d₂ ∈ quasiLieCentroidSubmodule R L := fun x y ↦ by
  rw [lieBracket_combineIdealEnd_left, lieBracket_combineIdealEnd_right]
  have ha := congrArg Subtype.val (hd₁ (projLeft hMN x) (projLeft hMN y))
  have hb := congrArg Subtype.val (hd₂ (projRight hMN x) (projRight hMN y))
  change (lieBracket (d₁ (projLeft hMN x)) (projLeft hMN y) : L) =
    (lieBracket (projLeft hMN x) (d₁ (projLeft hMN y)) : L) at ha
  change (lieBracket (d₂ (projRight hMN x)) (projRight hMN y) : L) =
    (lieBracket (projRight hMN x) (d₂ (projRight hMN y)) : L) at hb
  rw [ha, hb]

include hMN in
theorem combineIdealEnd_lieCentroid {d₁ : Module.End R M} {d₂ : Module.End R N}
    (hd₁ : d₁ ∈ lieCentroidSubmodule R M) (hd₂ : d₂ ∈ lieCentroidSubmodule R N) :
    combineIdealEnd hMN d₁ d₂ ∈ lieCentroidSubmodule R L := by
  rw [Subalgebra.mem_toSubmodule, mem_lieCentroidSubalgebra_iff, isLieCentroid_iff_left]
  intro x y
  rw [combineIdealEnd_lieBracket, lieBracket_combineIdealEnd_left]
  have ha := congrArg Subtype.val (hd₁ (projLeft hMN x) (projLeft hMN y)).1
  have hb := congrArg Subtype.val (hd₂ (projRight hMN x) (projRight hMN y)).1
  change (d₁ (lieBracket (projLeft hMN x) (projLeft hMN y)) : L) =
    (lieBracket (d₁ (projLeft hMN x)) (projLeft hMN y) : L) at ha
  change (d₂ (lieBracket (projRight hMN x) (projRight hMN y)) : L) =
    (lieBracket (d₂ (projRight hMN x)) (projRight hMN y) : L) at hb
  rw [ha, hb]

/-- Generic `LinearEquiv` decomposing an invariant submodule of `Module.End R L` over
complementary two-sided ideals `M` and `N`. -/
def idealEndDecompEquiv
    (S : Submodule R (Module.End R L))
    (SM : Submodule R (Module.End R M)) (SN : Submodule R (Module.End R N))
    (hM : ∀ d ∈ S, ∀ m ∈ M, d m ∈ M) (hN : ∀ d ∈ S, ∀ n ∈ N, d n ∈ N)
    (hrM : ∀ d (hd : d ∈ S), restrictIdealEnd M d (hM d hd) ∈ SM)
    (hrN : ∀ d (hd : d ∈ S), restrictIdealEnd N d (hN d hd) ∈ SN)
    (hc : ∀ d₁ ∈ SM, ∀ d₂ ∈ SN, combineIdealEnd hMN d₁ d₂ ∈ S) :
    S ≃ₗ[R] SM × SN where
  toFun d :=
    (⟨restrictIdealEnd M d.1 (hM d.1 d.2), hrM d.1 d.2⟩,
      ⟨restrictIdealEnd N d.1 (hN d.1 d.2), hrN d.1 d.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨combineIdealEnd hMN p.1.1 p.2.1, hc p.1.1 p.1.2 p.2.1 p.2.2⟩
  left_inv d := Subtype.ext <| combineIdealEnd_restrict hMN d.1 (hM d.1 d.2) (hN d.1 d.2)
  right_inv p := Prod.ext
    (Subtype.ext <| restrictIdealEnd_left_combineIdealEnd hMN p.1.1 p.2.1)
    (Subtype.ext <| restrictIdealEnd_right_combineIdealEnd hMN p.1.1 p.2.1)

end ComplementaryIdeals

/-! #### Explicit decomposition equivalences (part (ii)) -/

section DecompEquivs

variable (R L) (M N : RightLeibnizIdeal R L) (hMN : IsCompl M.toSubmodule N.toSubmodule)
  (hZ : lieCenter R L = ⊥)

/-- Part (ii)(a) (`LinearEquiv`): `Der^Lie(L) ≃ₗ[R] Der^Lie(M) × Der^Lie(N)` when
`Z^Lie(L) = ⊥`. -/
def lieDerivEquivProd :
    lieDerivSubmodule R L ≃ₗ[R] lieDerivSubmodule R M × lieDerivSubmodule R N :=
  idealEndDecompEquiv hMN (lieDerivSubmodule R L) (lieDerivSubmodule R M) (lieDerivSubmodule R N)
    (fun _ hd _ hm ↦ map_mem_left_of_mem_lieDeriv hMN hZ hd hm)
    (fun _ hd _ hn ↦ map_mem_right_of_mem_lieDeriv hMN hZ hd hn)
    (fun _ hd ↦ restrictIdealEnd_left_lieDeriv hd _)
    (fun _ hd ↦ restrictIdealEnd_left_lieDeriv hd _)
    (fun _ hd₁ _ hd₂ ↦ combineIdealEnd_lieDeriv hMN hd₁ hd₂)

/-- Part (ii)(a) (`LieEquiv`): `Der^Lie(L) ≃ₗ⁅R⁆ Der^Lie(M) × Der^Lie(N)` when
`Z^Lie(L) = ⊥`. -/
def lieDerivLieEquivProd :
    lieDerivLieSubalgebra R L ≃ₗ⁅R⁆ lieDerivLieSubalgebra R M × lieDerivLieSubalgebra R N where
  __ := lieDerivEquivProd R L M N hMN hZ
  map_lie' := by intros; apply Prod.ext <;> apply Subtype.ext <;> ext <;> rfl

/-- Part (ii)(b) (`LinearEquiv`): `GenDer^Lie(L) ≃ₗ[R] GenDer^Lie(M) × GenDer^Lie(N)` when
`Z^Lie(L) = ⊥`. -/
def genLieDerivEquivProd :
    genLieDerivSubmodule R L ≃ₗ[R] genLieDerivSubmodule R M × genLieDerivSubmodule R N :=
  idealEndDecompEquiv hMN (genLieDerivSubmodule R L)
    (genLieDerivSubmodule R M) (genLieDerivSubmodule R N)
    (fun _ hd _ hm ↦ map_mem_left_of_mem_genLieDeriv hMN hZ hd hm)
    (fun _ hd _ hn ↦ map_mem_right_of_mem_genLieDeriv hMN hZ hd hn)
    (fun _ hd ↦ restrictIdealEnd_left_genLieDeriv hMN hd _)
    (fun _ hd ↦ restrictIdealEnd_left_genLieDeriv hMN.symm hd _)
    (fun _ hd₁ _ hd₂ ↦ combineIdealEnd_genLieDeriv hMN hd₁ hd₂)

/-- Part (ii)(b) (`LieEquiv`): `GenDer^Lie(L) ≃ₗ⁅R⁆ GenDer^Lie(M) × GenDer^Lie(N)` when
`Z^Lie(L) = ⊥`. -/
def genLieDerivLieEquivProd :
    genLieDerivLieSubalgebra R L ≃ₗ⁅R⁆
      genLieDerivLieSubalgebra R M × genLieDerivLieSubalgebra R N where
  __ := genLieDerivEquivProd R L M N hMN hZ
  map_lie' := by intros; apply Prod.ext <;> apply Subtype.ext <;> ext <;> rfl

/-- Part (ii)(c) (`LinearEquiv`): `QDer^Lie(L) ≃ₗ[R] QDer^Lie(M) × QDer^Lie(N)` when
`Z^Lie(L) = ⊥`. -/
def quasiLieDerivEquivProd :
    quasiLieDerivSubmodule R L ≃ₗ[R] quasiLieDerivSubmodule R M × quasiLieDerivSubmodule R N :=
  idealEndDecompEquiv hMN (quasiLieDerivSubmodule R L)
    (quasiLieDerivSubmodule R M) (quasiLieDerivSubmodule R N)
    (fun _ hd _ hm ↦ map_mem_left_of_mem_quasiLieDeriv hMN hZ hd hm)
    (fun _ hd _ hn ↦ map_mem_right_of_mem_quasiLieDeriv hMN hZ hd hn)
    (fun _ hd ↦ restrictIdealEnd_left_quasiLieDeriv hMN hd _)
    (fun _ hd ↦ restrictIdealEnd_left_quasiLieDeriv hMN.symm hd _)
    (fun _ hd₁ _ hd₂ ↦ combineIdealEnd_quasiLieDeriv hMN hd₁ hd₂)

/-- Part (ii)(c) (`LieEquiv`): `QDer^Lie(L) ≃ₗ⁅R⁆ QDer^Lie(M) × QDer^Lie(N)` when
`Z^Lie(L) = ⊥`. -/
def quasiLieDerivLieEquivProd :
    quasiLieDerivLieSubalgebra R L ≃ₗ⁅R⁆
      quasiLieDerivLieSubalgebra R M × quasiLieDerivLieSubalgebra R N where
  __ := quasiLieDerivEquivProd R L M N hMN hZ
  map_lie' := by intros; apply Prod.ext <;> apply Subtype.ext <;> ext <;> rfl

/-- Part (ii)(d) (`LinearEquiv`): `Γ^Lie(L) ≃ₗ[R] Γ^Lie(M) × Γ^Lie(N)` when `Z^Lie(L) = ⊥`. -/
def lieCentroidEquivProd :
    lieCentroidSubmodule R L ≃ₗ[R] lieCentroidSubmodule R M × lieCentroidSubmodule R N :=
  idealEndDecompEquiv hMN (lieCentroidSubmodule R L)
    (lieCentroidSubmodule R M) (lieCentroidSubmodule R N)
    (fun _ hd _ hm ↦ map_mem_left_of_mem_lieCentroid hMN hZ hd hm)
    (fun _ hd _ hn ↦ map_mem_right_of_mem_lieCentroid hMN hZ hd hn)
    (fun _ hd ↦ restrictIdealEnd_left_lieCentroid hd _)
    (fun _ hd ↦ restrictIdealEnd_left_lieCentroid hd _)
    (fun _ hd₁ _ hd₂ ↦ combineIdealEnd_lieCentroid hMN hd₁ hd₂)

/-- Part (ii)(d) (`AlgEquiv`): `Γ^Lie(L) ≃ₐ[R] Γ^Lie(M) × Γ^Lie(N)` when `Z^Lie(L) = ⊥`. -/
def lieCentroidAlgEquivProd :
    lieCentroidSubalgebra R L ≃ₐ[R] lieCentroidSubalgebra R M × lieCentroidSubalgebra R N where
  toFun d := lieCentroidEquivProd R L M N hMN hZ d
  invFun p := (lieCentroidEquivProd R L M N hMN hZ).symm p
  left_inv d := (lieCentroidEquivProd R L M N hMN hZ).left_inv d
  right_inv p := (lieCentroidEquivProd R L M N hMN hZ).right_inv p
  map_mul' _ _ := by apply Prod.ext <;> apply Subtype.ext <;> ext <;> rfl
  map_add' _ _ := rfl
  commutes' _ := by apply Prod.ext <;> apply Subtype.ext <;> ext <;> rfl

/-- Part (ii)(e) (`LinearEquiv`): `QΓ^Lie(L) ≃ₗ[R] QΓ^Lie(M) × QΓ^Lie(N)` when `Z^Lie(L) = ⊥`. -/
def quasiLieCentroidEquivProd :
    quasiLieCentroidSubmodule R L ≃ₗ[R]
      quasiLieCentroidSubmodule R M × quasiLieCentroidSubmodule R N :=
  idealEndDecompEquiv hMN (quasiLieCentroidSubmodule R L)
    (quasiLieCentroidSubmodule R M) (quasiLieCentroidSubmodule R N)
    (fun _ hd _ hm ↦ map_mem_left_of_mem_quasiLieCentroid hMN hZ hd hm)
    (fun _ hd _ hn ↦ map_mem_right_of_mem_quasiLieCentroid hMN hZ hd hn)
    (fun _ hd ↦ restrictIdealEnd_left_quasiLieCentroid hd _)
    (fun _ hd ↦ restrictIdealEnd_left_quasiLieCentroid hd _)
    (fun _ hd₁ _ hd₂ ↦ combineIdealEnd_quasiLieCentroid hMN hd₁ hd₂)

section EquivSimp

variable {R L M N} {hMN : IsCompl M.toSubmodule N.toSubmodule} {hZ : lieCenter R L = ⊥}

@[simp] theorem lieDerivEquivProd_apply_fst_apply (d : lieDerivSubmodule R L) (m : M) :
    (((lieDerivEquivProd R L M N hMN hZ d).1.1 m : M) : L) = d.1 (m : L) := rfl
@[simp] theorem lieDerivEquivProd_apply_snd_apply (d : lieDerivSubmodule R L) (n : N) :
    (((lieDerivEquivProd R L M N hMN hZ d).2.1 n : N) : L) = d.1 (n : L) := rfl
@[simp] theorem lieDerivEquivProd_symm_apply_left
    (p : lieDerivSubmodule R M × lieDerivSubmodule R N) (m : M) :
    ((lieDerivEquivProd R L M N hMN hZ).symm p).1 (m : L) = (p.1.1 m : L) :=
  combineIdealEnd_coe_left hMN p.1.1 p.2.1 m
@[simp] theorem lieDerivEquivProd_symm_apply_right
    (p : lieDerivSubmodule R M × lieDerivSubmodule R N) (n : N) :
    ((lieDerivEquivProd R L M N hMN hZ).symm p).1 (n : L) = (p.2.1 n : L) :=
  combineIdealEnd_coe_right hMN p.1.1 p.2.1 n

@[simp] theorem lieDerivLieEquivProd_apply_fst_apply (d : lieDerivLieSubalgebra R L) (m : M) :
    (((lieDerivLieEquivProd R L M N hMN hZ d).1.1 m : M) : L) = d.1 (m : L) := rfl
@[simp] theorem lieDerivLieEquivProd_apply_snd_apply (d : lieDerivLieSubalgebra R L) (n : N) :
    (((lieDerivLieEquivProd R L M N hMN hZ d).2.1 n : N) : L) = d.1 (n : L) := rfl
@[simp] theorem lieDerivLieEquivProd_symm_apply_left
    (p : lieDerivLieSubalgebra R M × lieDerivLieSubalgebra R N) (m : M) :
    ((lieDerivLieEquivProd R L M N hMN hZ).symm p).1 (m : L) = (p.1.1 m : L) :=
  combineIdealEnd_coe_left hMN p.1.1 p.2.1 m
@[simp] theorem lieDerivLieEquivProd_symm_apply_right
    (p : lieDerivLieSubalgebra R M × lieDerivLieSubalgebra R N) (n : N) :
    ((lieDerivLieEquivProd R L M N hMN hZ).symm p).1 (n : L) = (p.2.1 n : L) :=
  combineIdealEnd_coe_right hMN p.1.1 p.2.1 n

@[simp] theorem genLieDerivEquivProd_apply_fst_apply (d : genLieDerivSubmodule R L) (m : M) :
    (((genLieDerivEquivProd R L M N hMN hZ d).1.1 m : M) : L) = d.1 (m : L) := rfl
@[simp] theorem genLieDerivEquivProd_apply_snd_apply (d : genLieDerivSubmodule R L) (n : N) :
    (((genLieDerivEquivProd R L M N hMN hZ d).2.1 n : N) : L) = d.1 (n : L) := rfl
@[simp] theorem genLieDerivEquivProd_symm_apply_left
    (p : genLieDerivSubmodule R M × genLieDerivSubmodule R N) (m : M) :
    ((genLieDerivEquivProd R L M N hMN hZ).symm p).1 (m : L) = (p.1.1 m : L) :=
  combineIdealEnd_coe_left hMN p.1.1 p.2.1 m
@[simp] theorem genLieDerivEquivProd_symm_apply_right
    (p : genLieDerivSubmodule R M × genLieDerivSubmodule R N) (n : N) :
    ((genLieDerivEquivProd R L M N hMN hZ).symm p).1 (n : L) = (p.2.1 n : L) :=
  combineIdealEnd_coe_right hMN p.1.1 p.2.1 n

@[simp] theorem genLieDerivLieEquivProd_apply_fst_apply (d : genLieDerivLieSubalgebra R L)
    (m : M) :
    (((genLieDerivLieEquivProd R L M N hMN hZ d).1.1 m : M) : L) = d.1 (m : L) := rfl
@[simp] theorem genLieDerivLieEquivProd_apply_snd_apply (d : genLieDerivLieSubalgebra R L)
    (n : N) :
    (((genLieDerivLieEquivProd R L M N hMN hZ d).2.1 n : N) : L) = d.1 (n : L) := rfl
@[simp] theorem genLieDerivLieEquivProd_symm_apply_left
    (p : genLieDerivLieSubalgebra R M × genLieDerivLieSubalgebra R N) (m : M) :
    ((genLieDerivLieEquivProd R L M N hMN hZ).symm p).1 (m : L) = (p.1.1 m : L) :=
  combineIdealEnd_coe_left hMN p.1.1 p.2.1 m
@[simp] theorem genLieDerivLieEquivProd_symm_apply_right
    (p : genLieDerivLieSubalgebra R M × genLieDerivLieSubalgebra R N) (n : N) :
    ((genLieDerivLieEquivProd R L M N hMN hZ).symm p).1 (n : L) = (p.2.1 n : L) :=
  combineIdealEnd_coe_right hMN p.1.1 p.2.1 n

@[simp] theorem quasiLieDerivEquivProd_apply_fst_apply (d : quasiLieDerivSubmodule R L)
    (m : M) :
    (((quasiLieDerivEquivProd R L M N hMN hZ d).1.1 m : M) : L) = d.1 (m : L) := rfl
@[simp] theorem quasiLieDerivEquivProd_apply_snd_apply (d : quasiLieDerivSubmodule R L)
    (n : N) :
    (((quasiLieDerivEquivProd R L M N hMN hZ d).2.1 n : N) : L) = d.1 (n : L) := rfl
@[simp] theorem quasiLieDerivEquivProd_symm_apply_left
    (p : quasiLieDerivSubmodule R M × quasiLieDerivSubmodule R N) (m : M) :
    ((quasiLieDerivEquivProd R L M N hMN hZ).symm p).1 (m : L) = (p.1.1 m : L) :=
  combineIdealEnd_coe_left hMN p.1.1 p.2.1 m
@[simp] theorem quasiLieDerivEquivProd_symm_apply_right
    (p : quasiLieDerivSubmodule R M × quasiLieDerivSubmodule R N) (n : N) :
    ((quasiLieDerivEquivProd R L M N hMN hZ).symm p).1 (n : L) = (p.2.1 n : L) :=
  combineIdealEnd_coe_right hMN p.1.1 p.2.1 n

@[simp] theorem quasiLieDerivLieEquivProd_apply_fst_apply (d : quasiLieDerivLieSubalgebra R L)
    (m : M) :
    (((quasiLieDerivLieEquivProd R L M N hMN hZ d).1.1 m : M) : L) = d.1 (m : L) := rfl
@[simp] theorem quasiLieDerivLieEquivProd_apply_snd_apply (d : quasiLieDerivLieSubalgebra R L)
    (n : N) :
    (((quasiLieDerivLieEquivProd R L M N hMN hZ d).2.1 n : N) : L) = d.1 (n : L) := rfl
@[simp] theorem quasiLieDerivLieEquivProd_symm_apply_left
    (p : quasiLieDerivLieSubalgebra R M × quasiLieDerivLieSubalgebra R N) (m : M) :
    ((quasiLieDerivLieEquivProd R L M N hMN hZ).symm p).1 (m : L) = (p.1.1 m : L) :=
  combineIdealEnd_coe_left hMN p.1.1 p.2.1 m
@[simp] theorem quasiLieDerivLieEquivProd_symm_apply_right
    (p : quasiLieDerivLieSubalgebra R M × quasiLieDerivLieSubalgebra R N) (n : N) :
    ((quasiLieDerivLieEquivProd R L M N hMN hZ).symm p).1 (n : L) = (p.2.1 n : L) :=
  combineIdealEnd_coe_right hMN p.1.1 p.2.1 n

@[simp] theorem lieCentroidEquivProd_apply_fst_apply (d : lieCentroidSubmodule R L) (m : M) :
    (((lieCentroidEquivProd R L M N hMN hZ d).1.1 m : M) : L) = d.1 (m : L) := rfl
@[simp] theorem lieCentroidEquivProd_apply_snd_apply (d : lieCentroidSubmodule R L) (n : N) :
    (((lieCentroidEquivProd R L M N hMN hZ d).2.1 n : N) : L) = d.1 (n : L) := rfl
@[simp] theorem lieCentroidEquivProd_symm_apply_left
    (p : lieCentroidSubmodule R M × lieCentroidSubmodule R N) (m : M) :
    ((lieCentroidEquivProd R L M N hMN hZ).symm p).1 (m : L) = (p.1.1 m : L) :=
  combineIdealEnd_coe_left hMN p.1.1 p.2.1 m
@[simp] theorem lieCentroidEquivProd_symm_apply_right
    (p : lieCentroidSubmodule R M × lieCentroidSubmodule R N) (n : N) :
    ((lieCentroidEquivProd R L M N hMN hZ).symm p).1 (n : L) = (p.2.1 n : L) :=
  combineIdealEnd_coe_right hMN p.1.1 p.2.1 n

@[simp] theorem lieCentroidAlgEquivProd_apply_fst_apply (d : lieCentroidSubalgebra R L)
    (m : M) :
    (((lieCentroidAlgEquivProd R L M N hMN hZ d).1.1 m : M) : L) = d.1 (m : L) := rfl
@[simp] theorem lieCentroidAlgEquivProd_apply_snd_apply (d : lieCentroidSubalgebra R L)
    (n : N) :
    (((lieCentroidAlgEquivProd R L M N hMN hZ d).2.1 n : N) : L) = d.1 (n : L) := rfl
@[simp] theorem lieCentroidAlgEquivProd_symm_apply_left
    (p : lieCentroidSubalgebra R M × lieCentroidSubalgebra R N) (m : M) :
    ((lieCentroidAlgEquivProd R L M N hMN hZ).symm p).1 (m : L) = (p.1.1 m : L) :=
  combineIdealEnd_coe_left hMN p.1.1 p.2.1 m
@[simp] theorem lieCentroidAlgEquivProd_symm_apply_right
    (p : lieCentroidSubalgebra R M × lieCentroidSubalgebra R N) (n : N) :
    ((lieCentroidAlgEquivProd R L M N hMN hZ).symm p).1 (n : L) = (p.2.1 n : L) :=
  combineIdealEnd_coe_right hMN p.1.1 p.2.1 n

@[simp] theorem quasiLieCentroidEquivProd_apply_fst_apply (d : quasiLieCentroidSubmodule R L)
    (m : M) :
    (((quasiLieCentroidEquivProd R L M N hMN hZ d).1.1 m : M) : L) = d.1 (m : L) := rfl
@[simp] theorem quasiLieCentroidEquivProd_apply_snd_apply (d : quasiLieCentroidSubmodule R L)
    (n : N) :
    (((quasiLieCentroidEquivProd R L M N hMN hZ d).2.1 n : N) : L) = d.1 (n : L) := rfl
@[simp] theorem quasiLieCentroidEquivProd_symm_apply_left
    (p : quasiLieCentroidSubmodule R M × quasiLieCentroidSubmodule R N) (m : M) :
    ((quasiLieCentroidEquivProd R L M N hMN hZ).symm p).1 (m : L) = (p.1.1 m : L) :=
  combineIdealEnd_coe_left hMN p.1.1 p.2.1 m
@[simp] theorem quasiLieCentroidEquivProd_symm_apply_right
    (p : quasiLieCentroidSubmodule R M × quasiLieCentroidSubmodule R N) (n : N) :
    ((quasiLieCentroidEquivProd R L M N hMN hZ).symm p).1 (n : L) = (p.2.1 n : L) :=
  combineIdealEnd_coe_right hMN p.1.1 p.2.1 n

end EquivSimp

end DecompEquivs

end

end DirectSumDecomposition

/-! ### 6. Lie closure of the quasi-Lie-centroid inside `GenDer^Lie(L)` -/

section QuasiCentroidLieClosure

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- The `R`-submodule of `Module.End R L` spanned by commutators `⁅a, b⁆` with `a ∈ S` and
`b ∈ T`. -/
def lieBracketSpanEnd (S T : Submodule R (Module.End R L)) : Submodule R (Module.End R L) :=
  Submodule.span R {w : Module.End R L | ∃ a ∈ S, ∃ b ∈ T, ⁅a, b⁆ = w}

theorem lieBracketSpanEnd_def (S T : Submodule R (Module.End R L)) :
    lieBracketSpanEnd S T =
      Submodule.span R {w : Module.End R L | ∃ a ∈ S, ∃ b ∈ T, ⁅a, b⁆ = w} :=
  rfl

theorem lie_mem_lieBracketSpanEnd {S T : Submodule R (Module.End R L)} {a b : Module.End R L}
    (ha : a ∈ S) (hb : b ∈ T) : ⁅a, b⁆ ∈ lieBracketSpanEnd S T :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem lieBracketSpanEnd_le_iff {S T W : Submodule R (Module.End R L)} :
    lieBracketSpanEnd S T ≤ W ↔ ∀ a ∈ S, ∀ b ∈ T, ⁅a, b⁆ ∈ W := by
  rw [lieBracketSpanEnd_def, Submodule.span_le]
  exact ⟨fun h a ha b hb ↦ h ⟨a, ha, b, hb, rfl⟩, fun h _ ⟨a, ha, b, hb, hw⟩ ↦ hw ▸ h a ha b hb⟩

variable (R L)

/-- The commutator submodule `[QΓ^Lie(L), QΓ^Lie(L)]` lies inside `QDer^Lie(L)`. -/
theorem lieBracketSpanEnd_quasiLieCentroid_le_quasiLieDeriv :
    lieBracketSpanEnd (quasiLieCentroidSubmodule R L) (quasiLieCentroidSubmodule R L) ≤
      quasiLieDerivSubmodule R L :=
  lieBracketSpanEnd_le_iff.mpr lieBracket_mem_quasiLieDeriv_of_mem_quasiLieCentroid

private theorem lie_mem_lieBracketSpanEnd_of_mem_bracket {x y : Module.End R L}
    (hx : x ∈ lieBracketSpanEnd (quasiLieCentroidSubmodule R L) (quasiLieCentroidSubmodule R L))
    (hy : y ∈ lieBracketSpanEnd (quasiLieCentroidSubmodule R L) (quasiLieCentroidSubmodule R L)) :
    ⁅x, y⁆ ∈ lieBracketSpanEnd (quasiLieCentroidSubmodule R L) (quasiLieCentroidSubmodule R L) := by
  have hyD : y ∈ quasiLieDerivSubmodule R L :=
    lieBracketSpanEnd_quasiLieCentroid_le_quasiLieDeriv R L hy
  change x ∈ Submodule.span R _ at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rw [lie_lie]
    have hby : ⁅b, y⁆ ∈ quasiLieCentroidSubmodule R L :=
      lieBracket_mem_quasiLieCentroid_of_mem_quasiLieCentroid_of_mem_quasiLieDeriv b hb y hyD
    have hay : ⁅a, y⁆ ∈ quasiLieCentroidSubmodule R L :=
      lieBracket_mem_quasiLieCentroid_of_mem_quasiLieCentroid_of_mem_quasiLieDeriv a ha y hyD
    exact Submodule.sub_mem _ (lie_mem_lieBracketSpanEnd ha hby) (lie_mem_lieBracketSpanEnd hb hay)
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [smul_lie]; exact Submodule.smul_mem _ r ha

/-- The Lie subalgebra `QΓ^Lie(L) + [QΓ^Lie(L), QΓ^Lie(L)] ≤ End_R(L)`. -/
def quasiCentroidLieClosure : LieSubalgebra R (Module.End R L) :=
  { quasiLieCentroidSubmodule R L ⊔
      lieBracketSpanEnd (quasiLieCentroidSubmodule R L) (quasiLieCentroidSubmodule R L) with
    lie_mem' := fun {x y} hx hy ↦ by
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
      have hx₂D : x₂ ∈ quasiLieDerivSubmodule R L :=
        lieBracketSpanEnd_quasiLieCentroid_le_quasiLieDeriv R L hx₂
      have hy₂D : y₂ ∈ quasiLieDerivSubmodule R L :=
        lieBracketSpanEnd_quasiLieCentroid_le_quasiLieDeriv R L hy₂
      rw [add_lie, lie_add, lie_add]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
      · exact Submodule.mem_sup_right (lie_mem_lieBracketSpanEnd hx₁ hy₁)
      · exact Submodule.mem_sup_left
          (lieBracket_mem_quasiLieCentroid_of_mem_quasiLieCentroid_of_mem_quasiLieDeriv
            x₁ hx₁ y₂ hy₂D)
      · exact Submodule.mem_sup_left
          (lieBracket_mem_quasiLieCentroid_of_mem_quasiLieDeriv_of_mem_quasiLieCentroid
            y₁ hy₁ x₂ hx₂D)
      · exact Submodule.mem_sup_right (lie_mem_lieBracketSpanEnd_of_mem_bracket R L hx₂ hy₂) }

@[simp] theorem quasiCentroidLieClosure_toSubmodule :
    (quasiCentroidLieClosure R L : Submodule R (Module.End R L)) =
      quasiLieCentroidSubmodule R L ⊔
        lieBracketSpanEnd (quasiLieCentroidSubmodule R L) (quasiLieCentroidSubmodule R L) :=
  rfl

@[simp] theorem mem_quasiCentroidLieClosure_iff {f : Module.End R L} :
    f ∈ quasiCentroidLieClosure R L ↔
      f ∈ quasiLieCentroidSubmodule R L ⊔
        lieBracketSpanEnd (quasiLieCentroidSubmodule R L) (quasiLieCentroidSubmodule R L) :=
  Iff.rfl

/-- Inclusion `QΓ^Lie(L) + [QΓ^Lie(L), QΓ^Lie(L)] ≤ GenDer^Lie(L)` as Lie subalgebras of
`Module.End R L`. -/
theorem quasiCentroidLieClosure_le_genLieDerivLieSubalgebra :
    quasiCentroidLieClosure R L ≤ genLieDerivLieSubalgebra R L := by
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule, quasiCentroidLieClosure_toSubmodule,
    genLieDerivLieSubalgebra_toSubmodule]
  exact sup_le (quasiLieCentroidSubmodule_le_genLieDerivSubmodule R L)
    ((lieBracketSpanEnd_quasiLieCentroid_le_quasiLieDeriv R L).trans
      (quasiLieDerivSubmodule_le_genLieDerivSubmodule R L))

/-- `quasiCentroidLieClosure R L` coincides with the Lie subalgebra generated by
`QΓ^Lie(L)`. -/
theorem quasiCentroidLieClosure_eq_lieSpan :
    quasiCentroidLieClosure R L =
      LieSubalgebra.lieSpan R (Module.End R L)
        (quasiLieCentroidSubmodule R L : Set (Module.End R L)) := by
  refine le_antisymm ?_ (LieSubalgebra.lieSpan_le.mpr fun _ hf ↦ Submodule.mem_sup_left hf)
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule, quasiCentroidLieClosure_toSubmodule]
  refine sup_le ?_ (lieBracketSpanEnd_le_iff.mpr fun a ha b hb ↦ ?_)
  · exact fun _ hf ↦ LieSubalgebra.subset_lieSpan hf
  · exact LieSubalgebra.lie_mem _
      (LieSubalgebra.subset_lieSpan ha) (LieSubalgebra.subset_lieSpan hb)

end QuasiCentroidLieClosure

end Papers.arxiv_2107_08210
