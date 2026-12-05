module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.QuadricOvoid
public import PaperLib.LinearAlgebra.QuadraticForm.CharTwoClassification
public import Mathlib.Algebra.Field.ZMod

import TauCeti.FieldTheory.Finite.Irreducible

/-!
# Elliptic Quadrics $Q^-(2r+1, q)$: Polar Duality, Hyperbolic Splitting, and Standard Model

This module develops the characteristic-free coordinate-free and standard-coordinate foundations
of nondegenerate elliptic quadrics $Q^-(2r+1, K)$ over arbitrary fields $K$ (including
characteristic $2$) on top of `PaperLib.LinearAlgebra.Projectivization.QuadricOvoid` and
`TauCeti.LinearAlgebra.QuadraticForm`:

1. **Polar subspaces and dimension duality**:
   `Papers.arxiv_2111_07350.polarSubmodule`, `Papers.arxiv_2111_07350.polarSubspace`,
   `Papers.arxiv_2111_07350.pointPolarHyperplane`, dimension complementarity
   `Papers.arxiv_2111_07350.finrank_add_finrank_polarSubmodule`, double-polar involution
   `Papers.arxiv_2111_07350.polarSubspace_polarSubspace`, hyperplane classification
   `Papers.arxiv_2111_07350.IsTangentHyperplane` /
   `Papers.arxiv_2111_07350.IsNonTangentHyperplane`, and the characteristic-dependent
   self-orthogonality dichotomy.
2. **Characteristic-free hyperbolic splitting and elliptic quadric forms**:
   `Papers.arxiv_2111_07350.hyperbolicPlaneForm`, hyperbolic partner theorems for isotropic
   and anisotropic vectors, `Papers.arxiv_2111_07350.IsEllipticQuadricForm`, hyperbolic
   splitting
   `Papers.arxiv_2111_07350.isEllipticQuadricForm_restrict_polarSubmodule_span_pair`,
   the characteristic-free Lam theorem
   `Papers.arxiv_2111_07350.maximal_isTotallyIsotropic_iff_finrank_eq`, and generators
   `Papers.arxiv_2111_07350.IsQuadricGenerator`.
3. **Standard coordinate model**:
   `Papers.arxiv_2111_07350.stdEllipticQuadricForm`, unconditional existence over every
   finite field `Papers.arxiv_2111_07350.exists_stdEllipticQuadricForm`, and a
   characteristic-$2$ witness on $Q^-(3, 2)$.

## Main declarations

- `Papers.arxiv_2111_07350.polarSubmodule`, `Papers.arxiv_2111_07350.polarSubspace`,
  `Papers.arxiv_2111_07350.pointPolarHyperplane`,
  `Papers.arxiv_2111_07350.IsTangentHyperplane`,
  `Papers.arxiv_2111_07350.IsNonTangentHyperplane`,
  `Papers.arxiv_2111_07350.finrank_add_finrank_polarSubmodule`,
  `Papers.arxiv_2111_07350.polarSubspace_polarSubspace`,
  `Papers.arxiv_2111_07350.existsUnique_pointPolarHyperplane_eq`.
- `Papers.arxiv_2111_07350.mem_pointPolarHyperplane_self_iff_of_two_ne_zero`,
  `Papers.arxiv_2111_07350.mem_pointPolarHyperplane_self_iff_of_odd_card`,
  `Papers.arxiv_2111_07350.mem_pointPolarHyperplane_self_of_two_eq_zero`.
- `Papers.arxiv_2111_07350.hyperbolicPlaneForm`,
  `Papers.arxiv_2111_07350.IsEllipticQuadricForm`,
  `Papers.arxiv_2111_07350.IsQuadricGenerator`,
  `Papers.arxiv_2111_07350.exists_isotropic_polar_eq_one_of_ker_eq_bot`,
  `Papers.arxiv_2111_07350.exists_isotropic_polar_eq_one_of_anisotropic`,
  `Papers.arxiv_2111_07350.isEllipticQuadricForm_restrict_polarSubmodule_span_pair`,
  `Papers.arxiv_2111_07350.isEllipticQuadricForm_hyperbolicPlaneForm_prod`,
  `Papers.arxiv_2111_07350.maximal_isTotallyIsotropic_iff_finrank_eq`,
  `Papers.arxiv_2111_07350.polarSubspace_inter_quadric_eq_of_isQuadricGenerator`.
- `Papers.arxiv_2111_07350.stdEllipticQuadricForm`,
  `Papers.arxiv_2111_07350.isEllipticQuadricForm_stdEllipticQuadricForm`,
  `Papers.arxiv_2111_07350.exists_stdEllipticQuadricForm`,
  `Papers.arxiv_2111_07350.isEllipticQuadricForm_stdEllipticQuadricForm_zmod_two`,
  `Papers.arxiv_2111_07350.exists_mem_pointPolarHyperplane_self_notMem_zmod_two`.

## Source correspondence

- `text12.tex` (`\label{sect:prelim}`, lines 20–29, 96–114):
  - Polarity, hyperplanes, and self-orthogonality: `polarSubmodule`, `polarSubspace`,
    `pointPolarHyperplane`, `IsTangentHyperplane`, `IsNonTangentHyperplane`,
    `mem_pointPolarHyperplane_self_iff_of_two_ne_zero`,
    `mem_pointPolarHyperplane_self_of_two_eq_zero`.
  - Elliptic quadric form, generators, and standard model: `IsEllipticQuadricForm`,
    `IsQuadricGenerator`, `stdEllipticQuadricForm`, `exists_stdEllipticQuadricForm`.

## Formalization Notes

- In `text12.tex` (`\label{sect:prelim}`, line 110), the
  preliminary remark states unconditionally that $P \in P^\perp$ if and only if
  $P \in \mathcal{Q}_r$. This characterization holds when $\mathrm{char}(K) \neq 2$
  (`mem_pointPolarHyperplane_self_iff_of_two_ne_zero` and
  `mem_pointPolarHyperplane_self_iff_of_odd_card`), whereas in characteristic $2$ the polar
  bilinear form is alternating and every projective point satisfies $P \in P^\perp$
  (`mem_pointPolarHyperplane_self_of_two_eq_zero`), including external points on
  $\mathcal{Q}^-(3, 2)$ (`exists_mem_pointPolarHyperplane_self_notMem_zmod_two`). The
  remainder of the paper distinguishes tangent and non-tangent hyperplanes correctly across all
  characteristics.
-/

@[expose] public section

namespace Papers.arxiv_2111_07350

open Projectivization
open Polynomial
open scoped LinearAlgebra.Projectivization

/-! ### 1. Polar subspaces and dimension duality -/

section PolarSubspace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The polar orthogonal submodule $W^\perp$ of `W : Submodule K V` with respect to the polar
bilinear form `Q.polarBilin`. -/
def polarSubmodule (Q : QuadraticForm K V) (W : Submodule K V) : Submodule K V :=
  LinearMap.BilinForm.orthogonal Q.polarBilin W

/-- Definitional unfolding of `Papers.arxiv_2111_07350.polarSubmodule`. -/
theorem polarSubmodule_def (Q : QuadraticForm K V) (W : Submodule K V) :
    polarSubmodule Q W = LinearMap.BilinForm.orthogonal Q.polarBilin W := rfl

/-- Membership in `polarSubmodule Q W` is polar-orthogonality to every vector in `W`. -/
@[simp, grind =]
theorem mem_polarSubmodule_iff {Q : QuadraticForm K V} {W : Submodule K V} {v : V} :
    v ∈ polarSubmodule Q W ↔ ∀ w ∈ W, QuadraticMap.polar Q w v = 0 := Iff.rfl

/-- The polar submodule of `⊥` is `⊤`. -/
@[simp, grind =]
theorem polarSubmodule_bot (Q : QuadraticForm K V) : polarSubmodule Q ⊥ = ⊤ := by
  ext v; simp

/-- `polarSubmodule Q` is antitone with respect to submodule inclusion. -/
theorem polarSubmodule_antitone (Q : QuadraticForm K V) : Antitone (polarSubmodule Q) :=
  fun _ _ h ↦ LinearMap.BilinForm.orthogonal_le h

/-- The polar submodule of a join is the meet of the polar submodules. -/
@[simp, grind =]
theorem polarSubmodule_sup (Q : QuadraticForm K V) (W₁ W₂ : Submodule K V) :
    polarSubmodule Q (W₁ ⊔ W₂) = polarSubmodule Q W₁ ⊓ polarSubmodule Q W₂ := by
  ext v
  simp only [Submodule.mem_inf, mem_polarSubmodule_iff, Submodule.mem_sup]
  refine ⟨fun h ↦ ⟨fun w hw ↦ h _ ⟨w, hw, 0, Submodule.zero_mem _, add_zero _⟩,
      fun w hw ↦ h _ ⟨0, Submodule.zero_mem _, w, hw, zero_add _⟩⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rw [QuadraticMap.polar_add_left, h₁ w₁ hw₁, h₂ w₂ hw₂, add_zero]

/-- Every submodule is contained in its double polar submodule. -/
theorem le_polarSubmodule_polarSubmodule (Q : QuadraticForm K V) (W : Submodule K V) :
    W ≤ polarSubmodule Q (polarSubmodule Q W) :=
  LinearMap.BilinForm.le_orthogonal_orthogonal Q.isSymm_polarBilin.isRefl

/-- Helper lemma: if `P ∈ S`, then `P.submodule ≤ S.submodule`. -/
theorem submodule_le_of_mem {P : ℙ K V} {S : Projectivization.Subspace K V} (h : P ∈ S) :
    P.submodule ≤ S.submodule := by
  have hsp := Subspace.submodule.monotone
    (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr h))
  rwa [Subspace.submodule_span_singleton] at hsp

/-- The polar projective subspace $S^\perp$ of `S : Projectivization.Subspace K V` with respect
to `Q`. -/
def polarSubspace (Q : QuadraticForm K V) (S : Projectivization.Subspace K V) :
    Projectivization.Subspace K V :=
  (polarSubmodule Q S.submodule).projectivization

/-- Definitional unfolding of `Papers.arxiv_2111_07350.polarSubspace`. -/
theorem polarSubspace_def (Q : QuadraticForm K V) (S : Projectivization.Subspace K V) :
    polarSubspace Q S = (polarSubmodule Q S.submodule).projectivization := rfl

/-- The underlying submodule of `polarSubspace Q S` is `polarSubmodule Q S.submodule`. -/
@[simp, grind =]
theorem submodule_polarSubspace (Q : QuadraticForm K V) (S : Projectivization.Subspace K V) :
    (polarSubspace Q S).submodule = polarSubmodule Q S.submodule :=
  Subspace.submodule.apply_symm_apply _

/-- A projective point `R` lies in `polarSubspace Q S` if and only if `R` is polar-orthogonal
to every point `P ∈ S`. -/
@[simp, grind =]
theorem mem_polarSubspace_iff {Q : QuadraticForm K V} {S : Projectivization.Subspace K V}
    {R : ℙ K V} :
    R ∈ polarSubspace Q S ↔ ∀ P ∈ S, ArePolarOrthogonal Q P R := by
  rw [polarSubspace_def, Submodule.mem_projectivization_iff_submodule_le]
  refine ⟨fun h P hP u hu v hv ↦ ?_, fun h v hv u hu ↦ ?_⟩
  · exact h hv u (submodule_le_of_mem hP hu)
  · by_cases hu0 : u = 0
    · simp [hu0]
    · have hP : mk K u hu0 ∈ S := (Subspace.mem_submodule_iff S hu0).mp hu
      have hvR : v ∈ R.submodule := hv
      change QuadraticMap.polar Q u v = 0
      exact h (mk K u hu0) hP u (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self u)
        v hvR

/-- The polar subspace of `⊥` is `⊤`. -/
@[simp, grind =]
theorem polarSubspace_bot (Q : QuadraticForm K V) : polarSubspace Q ⊥ = ⊤ :=
  Subspace.submodule.injective (by simp)

/-- `polarSubspace Q` is antitone on projective subspaces. -/
theorem polarSubspace_antitone (Q : QuadraticForm K V) : Antitone (polarSubspace Q) :=
  fun _ _ h ↦ Submodule.projectivization.monotone
    (polarSubmodule_antitone Q (Subspace.submodule.monotone h))

private lemma submodule_sup_subspace (S₁ S₂ : Projectivization.Subspace K V) :
    (S₁ ⊔ S₂).submodule = S₁.submodule ⊔ S₂.submodule :=
  le_antisymm (by
    have hle : S₁ ⊔ S₂ ≤ (S₁.submodule ⊔ S₂.submodule).projectivization :=
      sup_le ((Subspace.submodule.map_rel_iff).mp
        (le_sup_left.trans_eq (Subspace.submodule.apply_symm_apply _).symm))
        ((Subspace.submodule.map_rel_iff).mp
          (le_sup_right.trans_eq (Subspace.submodule.apply_symm_apply _).symm))
    simpa only [Subspace.submodule.apply_symm_apply] using Subspace.submodule.monotone hle)
    (sup_le (Subspace.submodule.monotone le_sup_left) (Subspace.submodule.monotone le_sup_right))

/-- The polar subspace of a join is the meet of the polar subspaces. -/
@[simp, grind =]
theorem polarSubspace_sup (Q : QuadraticForm K V) (S₁ S₂ : Projectivization.Subspace K V) :
    polarSubspace Q (S₁ ⊔ S₂) = polarSubspace Q S₁ ⊓ polarSubspace Q S₂ := by
  apply Subspace.submodule.injective
  rw [submodule_polarSubspace, submodule_sup_subspace, Subspace.submodule_inf,
    submodule_polarSubspace, submodule_polarSubspace]
  exact polarSubmodule_sup Q S₁.submodule S₂.submodule

/-- The polar hyperplane $P^\perp$ of a projective point `P : ℙ K V` with respect to `Q`. -/
def pointPolarHyperplane (Q : QuadraticForm K V) (P : ℙ K V) : Projectivization.Subspace K V :=
  polarSubspace Q (Subspace.span {P})

/-- Definitional unfolding of `Papers.arxiv_2111_07350.pointPolarHyperplane`. -/
theorem pointPolarHyperplane_def (Q : QuadraticForm K V) (P : ℙ K V) :
    pointPolarHyperplane Q P = polarSubspace Q (Subspace.span {P}) := rfl

/-- The underlying submodule of `pointPolarHyperplane Q P` is `polarSubmodule Q P.submodule`. -/
@[simp, grind =]
theorem submodule_pointPolarHyperplane (Q : QuadraticForm K V) (P : ℙ K V) :
    (pointPolarHyperplane Q P).submodule = polarSubmodule Q P.submodule := by
  rw [pointPolarHyperplane_def, submodule_polarSubspace, Subspace.submodule_span_singleton]

/-- A projective point `R` lies in `pointPolarHyperplane Q P` if and only if `P` and `R` are
polar-orthogonal. -/
@[simp, grind =]
theorem mem_pointPolarHyperplane_iff {Q : QuadraticForm K V} {P R : ℙ K V} :
    R ∈ pointPolarHyperplane Q P ↔ ArePolarOrthogonal Q P R := by
  rw [pointPolarHyperplane_def, mem_polarSubspace_iff]
  exact ⟨fun h ↦ h P (Subspace.subset_span _ rfl), fun h Q' hQ' ↦ by
    have hle : Q'.submodule ≤ P.submodule := by
      simpa [Subspace.submodule_span_singleton] using submodule_le_of_mem hQ'
    exact fun u hu v hv ↦ h u (hle hu) v hv⟩

/-- When `(2 : K) ≠ 0`, a point `P` lies in its own polar hyperplane `P^\perp` if and only if
`P ∈ projectiveQuadric Q`. -/
theorem mem_pointPolarHyperplane_self_iff_of_two_ne_zero {Q : QuadraticForm K V} (h2 : (2 : K) ≠ 0)
    (P : ℙ K V) :
    P ∈ pointPolarHyperplane Q P ↔ P ∈ projectiveQuadric Q := by
  rw [mem_pointPolarHyperplane_iff, arePolarOrthogonal_iff_rep, QuadraticMap.polar_self,
    nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero, or_iff_right h2, ← mem_projectiveQuadric_iff_rep]

/-- Over a finite field of odd cardinality, a point `P` lies in `P^\perp` if and only if
`P ∈ projectiveQuadric Q`. -/
theorem mem_pointPolarHyperplane_self_iff_of_odd_card [Finite K] {Q : QuadraticForm K V}
    (hodd : Odd (Nat.card K)) (P : ℙ K V) :
    P ∈ pointPolarHyperplane Q P ↔ P ∈ projectiveQuadric Q := by
  refine mem_pointPolarHyperplane_self_iff_of_two_ne_zero (fun h2 ↦ ?_) P
  cases nonempty_fintype K
  have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  have hdvd : ringChar K ∣ 2 := ringChar.dvd (by simpa using h2)
  have hchar : ringChar K = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one
  obtain ⟨n, _, hn⟩ := FiniteField.card K (ringChar K)
  have hcard : Nat.card K = 2 ^ n.1 := by rw [Nat.card_eq_fintype_card, hn, hchar]; rfl
  have heven : Even (Nat.card K) := by
    rw [hcard, ← Nat.succ_pred_eq_of_pos n.2, pow_succ, mul_comm]
    exact even_two_mul _
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- In characteristic `2`, the polar form is alternating, so every projective point `P` lies in
its own polar hyperplane `P^\perp`. -/
theorem mem_pointPolarHyperplane_self_of_two_eq_zero {Q : QuadraticForm K V} (h2 : (2 : K) = 0)
    (P : ℙ K V) :
    P ∈ pointPolarHyperplane Q P := by
  rw [mem_pointPolarHyperplane_iff, arePolarOrthogonal_iff_rep, QuadraticMap.polar_self,
    nsmul_eq_mul, Nat.cast_ofNat, h2, zero_mul]

/-- A projective subspace `H` is a *tangent hyperplane* of `Q` if `H = pointPolarHyperplane Q P`
for some point `P ∈ projectiveQuadric Q`. -/
def IsTangentHyperplane (Q : QuadraticForm K V) (H : Projectivization.Subspace K V) : Prop :=
  ∃ P ∈ projectiveQuadric Q, H = pointPolarHyperplane Q P

/-- Definitional unfolding of `Papers.arxiv_2111_07350.IsTangentHyperplane`. -/
theorem isTangentHyperplane_def (Q : QuadraticForm K V) (H : Projectivization.Subspace K V) :
    IsTangentHyperplane Q H = (∃ P ∈ projectiveQuadric Q, H = pointPolarHyperplane Q P) := rfl

/-- Characterization of `Papers.arxiv_2111_07350.IsTangentHyperplane`. -/
@[grind =]
theorem isTangentHyperplane_iff {Q : QuadraticForm K V} {H : Projectivization.Subspace K V} :
    IsTangentHyperplane Q H ↔ ∃ P ∈ projectiveQuadric Q, H = pointPolarHyperplane Q P := Iff.rfl

/-- A projective subspace `H` is a *non-tangent hyperplane* of `Q` if it is a projective hyperplane
(`Module.finrank K H.submodule + 1 = Module.finrank K V`) that is not a tangent hyperplane. -/
def IsNonTangentHyperplane (Q : QuadraticForm K V) (H : Projectivization.Subspace K V) :
    Prop :=
  Module.finrank K H.submodule + 1 = Module.finrank K V ∧ ¬ IsTangentHyperplane Q H

/-- Definitional unfolding of `Papers.arxiv_2111_07350.IsNonTangentHyperplane`. -/
theorem isNonTangentHyperplane_def (Q : QuadraticForm K V)
    (H : Projectivization.Subspace K V) :
    IsNonTangentHyperplane Q H =
      (Module.finrank K H.submodule + 1 = Module.finrank K V ∧ ¬ IsTangentHyperplane Q H) := rfl

/-- Characterization of `Papers.arxiv_2111_07350.IsNonTangentHyperplane`. -/
@[grind =]
theorem isNonTangentHyperplane_iff {Q : QuadraticForm K V}
    {H : Projectivization.Subspace K V} :
    IsNonTangentHyperplane Q H ↔
      Module.finrank K H.submodule + 1 = Module.finrank K V ∧ ¬ IsTangentHyperplane Q H := Iff.rfl

private lemma polarBilin_nondegenerate_of_ker_eq_bot {Q : QuadraticForm K V}
    (hker : LinearMap.ker Q.polarBilin = ⊥) : Q.polarBilin.Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft Q.isSymm_polarBilin.isRefl).mpr
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hker)

section FiniteDimDuality

variable [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- Dimension complementarity for polar submodules when `Q.polarBilin` has trivial kernel. -/
theorem finrank_add_finrank_polarSubmodule (hker : LinearMap.ker Q.polarBilin = ⊥)
    (W : Submodule K V) :
    Module.finrank K W + Module.finrank K (polarSubmodule Q W) = Module.finrank K V := by
  have h := LinearMap.BilinForm.finrank_orthogonal (polarBilin_nondegenerate_of_ker_eq_bot hker) W
  change Module.finrank K (polarSubmodule Q W) = Module.finrank K V - Module.finrank K W at h
  have hle : Module.finrank K W ≤ Module.finrank K V := Submodule.finrank_le W
  omega

/-- Double-polar involution for submodules when `Q.polarBilin` has trivial kernel. -/
theorem polarSubmodule_polarSubmodule (hker : LinearMap.ker Q.polarBilin = ⊥)
    (W : Submodule K V) :
    polarSubmodule Q (polarSubmodule Q W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal (polarBilin_nondegenerate_of_ker_eq_bot hker)
    Q.isSymm_polarBilin.isRefl W

/-- Double-polar involution for projective subspaces when `Q.polarBilin` has trivial kernel. -/
theorem polarSubspace_polarSubspace (hker : LinearMap.ker Q.polarBilin = ⊥)
    (S : Projectivization.Subspace K V) :
    polarSubspace Q (polarSubspace Q S) = S :=
  Subspace.submodule.injective (by
    rw [submodule_polarSubspace, submodule_polarSubspace, polarSubmodule_polarSubmodule hker])

/-- The polar hyperplane of a point has codimension `1` when `Q.polarBilin` has trivial kernel. -/
theorem finrank_submodule_pointPolarHyperplane_add_one (hker : LinearMap.ker Q.polarBilin = ⊥)
    (P : ℙ K V) :
    Module.finrank K (pointPolarHyperplane Q P).submodule + 1 = Module.finrank K V := by
  have h := finrank_add_finrank_polarSubmodule hker P.submodule
  rw [← submodule_pointPolarHyperplane Q P, P.finrank_submodule, add_comm] at h
  exact h

/-- `pointPolarHyperplane Q` is injective when `Q.polarBilin` has trivial kernel. -/
theorem pointPolarHyperplane_injective (hker : LinearMap.ker Q.polarBilin = ⊥) :
    Function.Injective (pointPolarHyperplane Q) := by
  intro P₁ P₂ h
  have hsub := congrArg (fun S ↦ (polarSubspace Q S).submodule) h
  simp only [pointPolarHyperplane_def, polarSubspace_polarSubspace hker,
    Subspace.submodule_span_singleton] at hsub
  exact submodule_injective hsub

/-- Every hyperplane in `ℙ K V` is `pointPolarHyperplane Q P` for a unique `P : ℙ K V` when
`Q.polarBilin` has trivial kernel. -/
theorem existsUnique_pointPolarHyperplane_eq (hker : LinearMap.ker Q.polarBilin = ⊥)
    {H : Projectivization.Subspace K V}
    (hH : Module.finrank K H.submodule + 1 = Module.finrank K V) :
    ∃! P : ℙ K V, H = pointPolarHyperplane Q P := by
  have hdim := finrank_add_finrank_polarSubmodule hker H.submodule
  have h1 : Module.finrank K (polarSubmodule Q H.submodule) = 1 := by omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := polarSubmodule Q H.submodule) (fun hb ↦ by rw [hb, finrank_bot] at h1; omega)
  let P : ℙ K V := mk K v hv0
  have hPsub : P.submodule = polarSubmodule Q H.submodule :=
    Submodule.eq_of_le_of_finrank_eq
      (by rw [submodule_mk, Submodule.span_singleton_le_iff_mem]; exact hv)
      (by rw [P.finrank_submodule, h1])
  have hH_eq : H = pointPolarHyperplane Q P := Subspace.submodule.injective (by
    rw [submodule_pointPolarHyperplane, hPsub, polarSubmodule_polarSubmodule hker])
  refine ⟨P, hH_eq, fun _ hP' ↦ pointPolarHyperplane_injective hker (hP'.symm.trans hH_eq)⟩

/-- A hyperplane is tangent if and only if its pole lies on `projectiveQuadric Q`. -/
theorem isTangentHyperplane_pointPolarHyperplane_iff (hker : LinearMap.ker Q.polarBilin = ⊥)
    (P : ℙ K V) :
    IsTangentHyperplane Q (pointPolarHyperplane Q P) ↔ P ∈ projectiveQuadric Q :=
  ⟨fun ⟨_, hP'Q, hP'⟩ ↦ pointPolarHyperplane_injective hker hP' ▸ hP'Q,
    fun hPQ ↦ ⟨P, hPQ, rfl⟩⟩

/-- A hyperplane is non-tangent if and only if it is the polar hyperplane of an external point
`P ∉ projectiveQuadric Q`. -/
theorem isNonTangentHyperplane_iff_exists_notMem (hker : LinearMap.ker Q.polarBilin = ⊥)
    {H : Projectivization.Subspace K V} :
    IsNonTangentHyperplane Q H ↔ ∃ P ∉ projectiveQuadric Q, H = pointPolarHyperplane Q P := by
  refine ⟨fun ⟨hdim, hnot⟩ ↦ ?_, ?_⟩
  · obtain ⟨P, rfl, _⟩ := existsUnique_pointPolarHyperplane_eq hker hdim
    exact ⟨P, fun hPQ ↦ hnot ⟨P, hPQ, rfl⟩, rfl⟩
  · rintro ⟨P, hPQ, rfl⟩
    exact ⟨finrank_submodule_pointPolarHyperplane_add_one hker P,
      fun ht ↦ hPQ ((isTangentHyperplane_pointPolarHyperplane_iff hker P).mp ht)⟩

end FiniteDimDuality

end PolarSubspace

/-! ### 2. Characteristic-free hyperbolic splitting and `IsEllipticQuadricForm` -/

section HyperbolicSplitting

section CommRing

/-- The canonical binary hyperbolic form `(x, y) ↦ x * y` on `K × K`, valid in all
characteristics (including characteristic `2`). -/
public abbrev hyperbolicPlaneForm (K : Type*) [CommRing K] : QuadraticForm K (K × K) :=
  QuadraticForm.hyperbolicPlaneForm K

variable (K : Type*) [CommRing K]

/-- Definitional unfolding of `Papers.arxiv_2111_07350.hyperbolicPlaneForm`. -/
theorem hyperbolicPlaneForm_def :
    hyperbolicPlaneForm K =
      LinearMap.BilinMap.toQuadraticMap
        ((LinearMap.mul K K).compl₁₂ (LinearMap.fst K K K) (LinearMap.snd K K K)) :=
  QuadraticForm.hyperbolicPlaneForm_def K

/-- Evaluating `hyperbolicPlaneForm K` at `(x, y)` gives `x * y`. -/
@[simp, grind =]
theorem hyperbolicPlaneForm_apply (x : K × K) : hyperbolicPlaneForm K x = x.1 * x.2 :=
  QuadraticForm.hyperbolicPlaneForm_apply K x

/-- Polar formula for `hyperbolicPlaneForm K`. -/
theorem polar_hyperbolicPlaneForm (x y : K × K) :
    QuadraticMap.polar (hyperbolicPlaneForm K) x y = x.1 * y.2 + x.2 * y.1 :=
  QuadraticForm.polar_hyperbolicPlaneForm K x y

end CommRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The polar bilinear form of `hyperbolicPlaneForm K` has trivial kernel in all
characteristics. -/
theorem ker_polarBilin_hyperbolicPlaneForm_eq_bot :
    LinearMap.ker (hyperbolicPlaneForm K).polarBilin = ⊥ :=
  LinearMap.BilinForm.Nondegenerate.ker_eq_bot
    (QuadraticForm.nondegenerate_polarBilin_hyperbolicPlaneForm K)

/-- Characteristic-free hyperbolic partner for a nonzero isotropic vector: when
`LinearMap.ker Q.polarBilin = ⊥`, any nonzero vector `v` with `Q v = 0` admits an isotropic
partner `w` with `QuadraticMap.polar Q v w = 1`. -/
theorem exists_isotropic_polar_eq_one_of_ker_eq_bot {Q : QuadraticForm K V}
    (hker : LinearMap.ker Q.polarBilin = ⊥) {v : V} (hv : v ≠ 0) (hvQ : Q v = 0) :
    ∃ w : V, Q w = 0 ∧ QuadraticMap.polar Q v w = 1 :=
  QuadraticMap.exists_isotropic_polar_eq_one_of_radical_eq_bot
    (le_antisymm (Q.radical_le_ker_polarBilin.trans hker.le) bot_le) hv hvQ

private lemma linearIndependent_hyperbolic {Q : QuadraticForm K V} {v w : V}
    (hvQ : Q v = 0) (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1) :
    LinearIndependent K ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • v + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 = 0 := by
    simpa [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
      hwQ, hvw] using congrArg (fun z ↦ QuadraticMap.polar Q z w) hsum
  have hc1 : c 1 = 0 := by
    simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
      hvQ, hvw] using congrArg (fun z ↦ QuadraticMap.polar Q v z) hsum
  intro i; fin_cases i <;> assumption

/-- Any hyperbolic pair `(v, w)` (`Q v = 0`, `Q w = 0`, `polar Q v w = 1`) spans a
`2`-dimensional subspace. -/
theorem finrank_span_hyperbolicPair {Q : QuadraticForm K V} {v w : V}
    (hvQ : Q v = 0) (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1) :
    Module.finrank K (Submodule.span K {v, w}) = 2 := by
  have hli := linearIndependent_hyperbolic hvQ hwQ hvw
  have hsp : Submodule.span K (Set.range ![v, w]) = Submodule.span K {v, w} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]

/-- Any hyperbolic pair `(v, w)` spans a subspace `H` complementary to `polarSubmodule Q H`
(without any characteristic or finite-dimensionality hypothesis). -/
theorem isCompl_span_hyperbolicPair_polarSubmodule (Q : QuadraticForm K V) {v w : V}
    (hvQ : Q v = 0) (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1) :
    IsCompl (Submodule.span K {v, w}) (polarSubmodule Q (Submodule.span K {v, w})) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hxH hxU ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxH
    have hvx : QuadraticMap.polar Q v (a • v + b • w) = 0 :=
      (mem_polarSubmodule_iff.mp hxU) v (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
    have hwx : QuadraticMap.polar Q w (a • v + b • w) = 0 :=
      (mem_polarSubmodule_iff.mp hxU) w (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
    have hb : b = 0 := by
      simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        hvQ, hvw] using hvx
    have ha : a = 0 := by
      simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        hwQ, QuadraticMap.polar_comm Q w v, hvw] using hwx
    simp [ha, hb]
  · intro z _
    let a : K := QuadraticMap.polar Q w z
    let b : K := QuadraticMap.polar Q v z
    rw [← add_sub_cancel (a • v + b • w) z]
    refine Submodule.add_mem_sup (Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩)
      (mem_polarSubmodule_iff.mpr fun x hx ↦ ?_)
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hx
    have h1 : QuadraticMap.polar Q v (z - (a • v + b • w)) = 0 := by
      simp [QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hvQ, hvw, b]
    have h2 : QuadraticMap.polar Q w (z - (a • v + b • w)) = 0 := by
      simp [QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hwQ,
        QuadraticMap.polar_comm Q w v, hvw, a]
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      h1, h2, smul_zero, smul_zero, add_zero]

/-- The restriction of `Q` to the span of a hyperbolic pair `(v, w)` is isometric to
`hyperbolicPlaneForm K` in all characteristics. -/
noncomputable def isometryEquivHyperbolicPlaneForm (Q : QuadraticForm K V) {v w : V}
    (hvQ : Q v = 0) (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1) :
    (hyperbolicPlaneForm K).IsometryEquiv (Q.restrict (Submodule.span K {v, w})) where
  toFun p := ⟨p.1 • v + p.2 • w, Submodule.mem_span_pair.mpr ⟨p.1, p.2, rfl⟩⟩
  invFun x := (QuadraticMap.polar Q x.1 w, QuadraticMap.polar Q v x.1)
  map_add' p q := Subtype.ext (by simp [add_smul]; module)
  map_smul' c p := Subtype.ext (by simp [smul_smul])
  left_inv p := Prod.ext
    (by simp [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
      hwQ, hvw])
    (by simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
      hvQ, hvw])
  right_inv x := Subtype.ext <| by
    obtain ⟨a, b, hx⟩ := Submodule.mem_span_pair.mp x.2
    change QuadraticMap.polar Q (x : V) w • v + QuadraticMap.polar Q v (x : V) • w = (x : V)
    rw [← hx]
    simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_self, hvQ, hwQ, hvw,
      smul_zero, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
  map_app' p := by
    change Q (p.1 • v + p.2 • w) = p.1 * p.2
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_right, hvQ, hwQ, hvw]
    simp

/-- Evaluating `isometryEquivHyperbolicPlaneForm` sends `(a, b)` to `a • v + b • w`. -/
@[simp, grind =]
theorem coe_isometryEquivHyperbolicPlaneForm_apply (Q : QuadraticForm K V) {v w : V}
    (hvQ : Q v = 0) (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1) (p : K × K) :
    (isometryEquivHyperbolicPlaneForm Q hvQ hwQ hvw p : V) = p.1 • v + p.2 • w := rfl

/-- Any hyperbolic pair `(v, w)` induces an orthogonal sum isometry
`((hyperbolicPlaneForm K).prod (Q.restrict (polarSubmodule Q (Submodule.span K {v, w})))) ≃ Q`
in arbitrary characteristic. -/
noncomputable def isometryEquivHyperbolicProdPolar (Q : QuadraticForm K V) {v w : V}
    (hvQ : Q v = 0) (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1) :
    ((hyperbolicPlaneForm K).prod
      (Q.restrict (polarSubmodule Q (Submodule.span K {v, w})))).IsometryEquiv Q :=
  ((isometryEquivHyperbolicPlaneForm Q hvQ hwQ hvw).prod (QuadraticMap.IsometryEquiv.refl _)).trans
    (QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q (Submodule.span K {v, w})
      (isCompl_span_hyperbolicPair_polarSubmodule Q hvQ hwQ hvw))

/-- If `Q.polarBilin` has trivial kernel, then so does the restriction of `Q` to the polar
complement of any hyperbolic pair `(v, w)`. -/
theorem ker_polarBilin_restrict_polarSubmodule_span_pair_eq_bot {Q : QuadraticForm K V}
    (hker : LinearMap.ker Q.polarBilin = ⊥) {v w : V}
    (hvQ : Q v = 0) (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1) :
    LinearMap.ker (Q.restrict (polarSubmodule Q (Submodule.span K {v, w}))).polarBilin = ⊥ := by
  let H := Submodule.span K {v, w}
  let U := polarSubmodule Q H
  have hcomp := isCompl_span_hyperbolicPair_polarSubmodule Q hvQ hwQ hvw
  rw [Submodule.eq_bot_iff]
  intro u hu
  have huU : ∀ y ∈ U, QuadraticMap.polar Q u y = 0 := fun y hy ↦ by
    simpa [QuadraticMap.polarBilin_apply_apply, LinearMap.domRestrict₁₂_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp hu) ⟨y, hy⟩
  have huV : (u : V) ∈ LinearMap.ker Q.polarBilin := by
    rw [LinearMap.mem_ker]; ext z
    obtain ⟨h, hh, y, hy, rfl⟩ :=
      Submodule.mem_sup.mp (hcomp.sup_eq_top ▸ Submodule.mem_top (x := z))
    have huh : QuadraticMap.polar Q (u : V) h = 0 := by
      rw [QuadraticMap.polar_comm]; exact (mem_polarSubmodule_iff.mp u.2) h hh
    simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_right, huh, huU y hy]
  rw [hker, Submodule.mem_bot] at huV
  exact Subtype.ext huV

/-- If `LinearMap.ker Q.polarBilin = ⊥` and `projectiveQuadric Q` is nonempty, then every
anisotropic vector `v₀` (`Q v₀ ≠ 0`) has an isotropic partner `v₂` with
`QuadraticMap.polar Q v₀ v₂ = 1`. -/
theorem exists_isotropic_polar_eq_one_of_anisotropic {Q : QuadraticForm K V}
    (hker : LinearMap.ker Q.polarBilin = ⊥) (hiso : ∃ p : ℙ K V, p ∈ projectiveQuadric Q)
    {v₀ : V} (hv₀ : Q v₀ ≠ 0) :
    ∃ v₂ : V, v₂ ≠ 0 ∧ Q v₂ = 0 ∧ QuadraticMap.polar Q v₀ v₂ = 1 := by
  obtain ⟨p, hpQ⟩ := hiso
  obtain ⟨f, hfQ, hef⟩ := exists_isotropic_polar_eq_one_of_ker_eq_bot hker p.rep_ne_zero
    (mem_projectiveQuadric_iff_rep.mp hpQ)
  let e : V := p.rep
  have heQ : Q e = 0 := mem_projectiveQuadric_iff_rep.mp hpQ
  let H := Submodule.span K {e, f}
  let U := polarSubmodule Q H
  have hcomp := isCompl_span_hyperbolicPair_polarSubmodule Q heQ hfQ hef
  obtain ⟨h, hh, u, hu, hsum⟩ :=
    Submodule.mem_sup.mp (hcomp.sup_eq_top ▸ Submodule.mem_top (x := v₀))
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hh
  have hue : QuadraticMap.polar Q u e = 0 := by
    rw [QuadraticMap.polar_comm]
    exact (mem_polarSubmodule_iff.mp hu) e (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
  have huf : QuadraticMap.polar Q u f = 0 := by
    rw [QuadraticMap.polar_comm]
    exact (mem_polarSubmodule_iff.mp hu) f (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
  have hpol_e : QuadraticMap.polar Q v₀ e = b := by
    rw [← hsum, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
      heQ, QuadraticMap.polar_comm Q f e, hef, hue]
    simp
  have hpol_f : QuadraticMap.polar Q v₀ f = a := by
    rw [← hsum, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self,
      hfQ, hef, huf]
    simp
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · subst ha hb
      simp only [zero_smul, add_zero, zero_add] at hsum
      have hu0 : u ≠ 0 := fun h0 ↦ hv₀ (by rw [← hsum, h0, map_zero])
      have hkerU := ker_polarBilin_restrict_polarSubmodule_span_pair_eq_bot hker heQ hfQ hef
      obtain ⟨u₁, hu₁⟩ : ∃ u₁ ∈ U, QuadraticMap.polar Q u u₁ ≠ 0 := by
        by_contra hno
        push Not at hno
        have hmem : (⟨u, hu⟩ : U) ∈ LinearMap.ker (Q.restrict U).polarBilin := by
          rw [LinearMap.mem_ker]; ext ⟨y, hy⟩; exact hno y hy
        rw [hkerU, Submodule.mem_bot] at hmem
        exact hu0 (congrArg Subtype.val hmem)
      let u₂ := (QuadraticMap.polar Q u u₁)⁻¹ • u₁
      have hu₂U : u₂ ∈ U := U.smul_mem _ hu₁.1
      have hpol_uu₂ : QuadraticMap.polar Q u u₂ = 1 := by
        simp [u₂, QuadraticMap.polar_smul_right, hu₁.2]
      have hu₂e : QuadraticMap.polar Q e u₂ = 0 :=
        (mem_polarSubmodule_iff.mp hu₂U) e (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
      have hu₂f : QuadraticMap.polar Q f u₂ = 0 :=
        (mem_polarSubmodule_iff.mp hu₂U) f (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
      let v₂ : V := e - Q u₂ • f + u₂
      have hv₂_pol : QuadraticMap.polar Q v₀ v₂ = 1 := by
        rw [← hsum, QuadraticMap.polar_add_right, QuadraticMap.polar_sub_right,
          QuadraticMap.polar_smul_right, hue, huf, hpol_uu₂]
        simp
      refine ⟨v₂, fun h0 ↦ ?_, ?_, hv₂_pol⟩
      · rw [h0, QuadraticMap.polar_zero_right] at hv₂_pol; exact one_ne_zero hv₂_pol.symm
      · have hQef : Q (e - Q u₂ • f) = -Q u₂ := by
          rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, Q.map_smul, heQ, hfQ,
            QuadraticMap.polar_smul_right, hef]
          simp
        rw [show v₂ = (e - Q u₂ • f) + u₂ from rfl, QuadraticMap.map_add Q, hQef,
          QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left, hu₂e, hu₂f]
        simp
    · refine ⟨b⁻¹ • e, smul_ne_zero (inv_ne_zero hb) p.rep_ne_zero,
        by simp [Q.map_smul, heQ], ?_⟩
      rw [QuadraticMap.polar_smul_right, hpol_e, smul_eq_mul, inv_mul_cancel₀ hb]
  · have hf0 : f ≠ 0 := fun h0 ↦ by
      rw [h0, QuadraticMap.polar_zero_right] at hef; exact one_ne_zero hef.symm
    refine ⟨a⁻¹ • f, smul_ne_zero (inv_ne_zero ha) hf0, by simp [Q.map_smul, hfQ], ?_⟩
    rw [QuadraticMap.polar_smul_right, hpol_f, smul_eq_mul, inv_mul_cancel₀ ha]

/-- A quadratic form `Q : QuadraticForm K V` is an *elliptic quadric form of rank `r`*
(representing $Q^-(2r+1, K)$) if `dim V = 2 * r + 2`, `LinearMap.ker Q.polarBilin = ⊥`,
there exists a totally isotropic subspace of dimension `r`, and every totally isotropic subspace
has dimension at most `r`. -/
def IsEllipticQuadricForm (r : ℕ) (Q : QuadraticForm K V) : Prop :=
  Module.finrank K V = 2 * r + 2 ∧
  LinearMap.ker Q.polarBilin = ⊥ ∧
  (∃ W : Submodule K V, Q.IsTotallyIsotropic W ∧ Module.finrank K W = r) ∧
  (∀ W : Submodule K V, Q.IsTotallyIsotropic W → Module.finrank K W ≤ r)

/-- Definitional unfolding of `Papers.arxiv_2111_07350.IsEllipticQuadricForm`. -/
theorem isEllipticQuadricForm_def (r : ℕ) (Q : QuadraticForm K V) :
    IsEllipticQuadricForm r Q =
      (Module.finrank K V = 2 * r + 2 ∧
      LinearMap.ker Q.polarBilin = ⊥ ∧
      (∃ W : Submodule K V, Q.IsTotallyIsotropic W ∧ Module.finrank K W = r) ∧
      (∀ W : Submodule K V, Q.IsTotallyIsotropic W → Module.finrank K W ≤ r)) := rfl

/-- Characterization of `Papers.arxiv_2111_07350.IsEllipticQuadricForm`. -/
@[grind =]
theorem isEllipticQuadricForm_iff {r : ℕ} {Q : QuadraticForm K V} :
    IsEllipticQuadricForm r Q ↔
      Module.finrank K V = 2 * r + 2 ∧
      LinearMap.ker Q.polarBilin = ⊥ ∧
      (∃ W : Submodule K V, Q.IsTotallyIsotropic W ∧ Module.finrank K W = r) ∧
      (∀ W : Submodule K V, Q.IsTotallyIsotropic W → Module.finrank K W ≤ r) := Iff.rfl

/-- An elliptic quadric space has positive finite dimension `2 * r + 2`, hence is
finite-dimensional. -/
theorem IsEllipticQuadricForm.finiteDimensional {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) : FiniteDimensional K V :=
  Module.finite_of_finrank_pos (by rw [hQ.1]; omega)

/-- An elliptic quadric form is nondegenerate in all characteristics. -/
theorem IsEllipticQuadricForm.nondegenerate {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) : Q.Nondegenerate :=
  QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot hQ.2.1

/-- Dimension formula `Module.finrank K V = 2 * r + 2` for an elliptic quadric form. -/
theorem IsEllipticQuadricForm.finrank_eq {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) : Module.finrank K V = 2 * r + 2 := hQ.1

/-- Trivial polar kernel for an elliptic quadric form. -/
theorem IsEllipticQuadricForm.ker_polarBilin_eq_bot {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) : LinearMap.ker Q.polarBilin = ⊥ := hQ.2.1

/-- Every elliptic quadric form of rank `r` admits a totally isotropic subspace of dimension `r`. -/
theorem IsEllipticQuadricForm.exists_totallyIsotropic {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) :
    ∃ W : Submodule K V, Q.IsTotallyIsotropic W ∧ Module.finrank K W = r := hQ.2.2.1

/-- Every totally isotropic subspace of an elliptic quadric form has dimension at most `r`. -/
theorem IsEllipticQuadricForm.finrank_le {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) {W : Submodule K V} (hW : Q.IsTotallyIsotropic W) :
    Module.finrank K W ≤ r := hQ.2.2.2 W hW

/-- An elliptic quadric form of rank `0` is a `2`-dimensional nondegenerate anisotropic
quadratic form. -/
theorem isEllipticQuadricForm_zero_iff {Q : QuadraticForm K V} :
    IsEllipticQuadricForm 0 Q ↔
      Module.finrank K V = 2 ∧ LinearMap.ker Q.polarBilin = ⊥ ∧ Q.Anisotropic := by
  refine ⟨fun ⟨hdim, hker, _, hle⟩ ↦ ⟨hdim, hker, fun v hv ↦ ?_⟩,
    fun ⟨hdim, hker, han⟩ ↦ ⟨hdim, hker, ⟨⊥, QuadraticMap.isTotallyIsotropic_bot, finrank_bot _ _⟩,
      fun W hW ↦ ?_⟩⟩
  · have hsp := hle (K ∙ v) (QuadraticMap.isTotallyIsotropic_span_singleton_iff.mpr hv)
    by_contra hv0
    rw [finrank_span_singleton hv0] at hsp
    omega
  · have hbot : W = ⊥ := (Submodule.eq_bot_iff W).mpr fun v hv ↦ han v (hW.apply_eq_zero hv)
    rw [hbot, finrank_bot]

/-- Isometric quadratic forms have the same `IsEllipticQuadricForm r` status. -/
theorem isEllipticQuadricForm_iff_of_isometryEquiv {V' : Type*} [AddCommGroup V'] [Module K V']
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V'} (e : Q₁.IsometryEquiv Q₂) {r : ℕ} :
    IsEllipticQuadricForm r Q₁ ↔ IsEllipticQuadricForm r Q₂ := by
  have he_ker : LinearMap.ker Q₁.polarBilin = ⊥ ↔ LinearMap.ker Q₂.polarBilin = ⊥ := by
    have hpol : ∀ x y : V, QuadraticMap.polar Q₂ (e x) (e y) = QuadraticMap.polar Q₁ x y :=
      fun x y ↦ by simp [QuadraticMap.polar, ← map_add, e.map_app]
    simp only [Submodule.eq_bot_iff, LinearMap.mem_ker, LinearMap.ext_iff,
      QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply]
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
    · have h0 : e.symm y = 0 := h (e.symm y) fun x ↦ by
        have h' := hy (e x); rwa [← e.apply_symm_apply y, hpol (e.symm y) x] at h'
      exact e.symm.injective (h0.trans (map_zero _).symm)
    · have h0 : e x = 0 := h (e x) fun y ↦ by
        have h' := hx (e.symm y); rwa [← e.apply_symm_apply y, hpol x (e.symm y)]
      exact e.injective (h0.trans (map_zero _).symm)
  have he_ti : ∀ W : Submodule K V,
      Q₂.IsTotallyIsotropic (W.map e.toLinearEquiv.toLinearMap) ↔ Q₁.IsTotallyIsotropic W :=
    fun W ↦ by
      rw [QuadraticMap.isTotallyIsotropic_iff, QuadraticMap.isTotallyIsotropic_iff]
      refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
      · rw [← e.map_app x]; exact h (e x) (Submodule.mem_map_of_mem hx)
      · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
        change Q₂ (e x) = 0; rw [e.map_app]; exact h x hx
  refine ⟨fun ⟨hd, hk, ⟨W, hW, hWd⟩, hle⟩ ↦ ⟨e.toLinearEquiv.finrank_eq.symm.trans hd,
    he_ker.mp hk, ⟨W.map e.toLinearEquiv.toLinearMap, (he_ti W).mpr hW,
      (LinearEquiv.finrank_map_eq _ W).trans hWd⟩, fun W' hW' ↦ ?_⟩,
    fun ⟨hd, hk, ⟨W', hW', hWd⟩, hle⟩ ↦ ⟨e.toLinearEquiv.finrank_eq.trans hd,
    he_ker.mpr hk, ⟨W'.map e.symm.toLinearEquiv.toLinearMap, ?_, ?_⟩, fun W hW ↦ ?_⟩⟩
  · have hW : Q₁.IsTotallyIsotropic (W'.map e.symm.toLinearEquiv.toLinearMap) :=
      QuadraticMap.isTotallyIsotropic_iff.mpr fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
        simpa [e.symm.map_app] using hW'.apply_eq_zero hy
    simpa [LinearEquiv.finrank_map_eq] using hle _ hW
  · refine QuadraticMap.isTotallyIsotropic_iff.mpr fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    simpa [e.symm.map_app] using hW'.apply_eq_zero hy
  · simpa [LinearEquiv.finrank_map_eq] using hWd
  · rw [← LinearEquiv.finrank_map_eq e.toLinearEquiv W]; exact hle _ ((he_ti W).mpr hW)

/-- Equivalent quadratic forms have the same `IsEllipticQuadricForm r` status. -/
theorem isEllipticQuadricForm_iff_of_equivalent {V' : Type*} [AddCommGroup V'] [Module K V']
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V'} (h : Q₁.Equivalent Q₂) {r : ℕ} :
    IsEllipticQuadricForm r Q₁ ↔ IsEllipticQuadricForm r Q₂ := by
  obtain ⟨e⟩ := h; exact isEllipticQuadricForm_iff_of_isometryEquiv e

/-- Scaling by a nonzero scalar preserves `IsEllipticQuadricForm r`. -/
theorem isEllipticQuadricForm_smul_iff {c : K} (hc : c ≠ 0) {r : ℕ} {Q : QuadraticForm K V} :
    IsEllipticQuadricForm r (c • Q) ↔ IsEllipticQuadricForm r Q := by
  have hker : LinearMap.ker (c • Q).polarBilin = LinearMap.ker Q.polarBilin := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, QuadraticMap.polarBilin_apply_apply,
      LinearMap.zero_apply]
    refine forall_congr' fun y ↦ ?_
    simp only [QuadraticMap.polar, smul_apply, smul_eq_mul]
    rw [← mul_sub, ← mul_sub, mul_eq_zero, or_iff_right hc]
  have hti : ∀ W : Submodule K V, (c • Q).IsTotallyIsotropic W ↔ Q.IsTotallyIsotropic W :=
    fun W ↦ by simp [QuadraticMap.isTotallyIsotropic_iff, hc]
  simp only [isEllipticQuadricForm_iff, hker, hti]

private lemma totallyIsotropic_adjoin_span_pair_left {Q : QuadraticForm K V} {v w : V}
    (hvQ : Q v = 0) {T : Submodule K (polarSubmodule Q (Submodule.span K {v, w}))}
    (hT : (Q.restrict (polarSubmodule Q (Submodule.span K {v, w}))).IsTotallyIsotropic T) :
    Q.IsTotallyIsotropic
      ((K ∙ v) ⊔ T.map (polarSubmodule Q (Submodule.span K {v, w})).subtype) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
  have hvu : QuadraticMap.polar Q v u.1 = 0 :=
    (mem_polarSubmodule_iff.mp u.2) v (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
  rw [QuadraticMap.map_add Q, Q.map_smul, hvQ, QuadraticMap.polar_smul_left,
    Submodule.coe_subtype, hvu]
  simpa using hT.apply_eq_zero hu

private lemma finrank_adjoin_span_pair_left {Q : QuadraticForm K V} {v w : V}
    (hvQ : Q v = 0) (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1)
    [FiniteDimensional K V] (T : Submodule K (polarSubmodule Q (Submodule.span K {v, w}))) :
    Module.finrank K ↥((K ∙ v) ⊔ T.map (polarSubmodule Q (Submodule.span K {v, w})).subtype) =
      Module.finrank K T + 1 := by
  have hv0 : v ≠ 0 := fun h ↦ by
    rw [h, QuadraticMap.polar_zero_left] at hvw; exact one_ne_zero hvw.symm
  have hcomp := isCompl_span_hyperbolicPair_polarSubmodule Q hvQ hwQ hvw
  have hdisj : Disjoint (K ∙ v)
      (T.map (polarSubmodule Q (Submodule.span K {v, w})).subtype) :=
    hcomp.disjoint.mono
      (by
        rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
      (Submodule.map_subtype_le _ T)
  have hsum :=
    Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v)
      (T.map (polarSubmodule Q (Submodule.span K {v, w})).subtype)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0,
    Submodule.finrank_map_subtype_eq, add_comm] at hsum
  exact hsum

private lemma polar_pair_map_of_totallyIsotropic {Q : QuadraticForm K V} {v w : V}
    (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1)
    [FiniteDimensional K V] {W : Submodule K V} (hW : Q.IsTotallyIsotropic W) :
    Module.finrank K W ≤
      Module.finrank K (W.comap (polarSubmodule Q (Submodule.span K {v, w})).subtype) + 2 ∧
    (Module.finrank K W =
      Module.finrank K (W.comap (polarSubmodule Q (Submodule.span K {v, w})).subtype) + 2 →
      ∃ T : Submodule K (polarSubmodule Q (Submodule.span K {v, w})),
        (Q.restrict (polarSubmodule Q (Submodule.span K {v, w}))).IsTotallyIsotropic T ∧
        Module.finrank K T =
          Module.finrank K (W.comap (polarSubmodule Q (Submodule.span K {v, w})).subtype) + 1) := by
  set U := polarSubmodule Q (Submodule.span K {v, w})
  let φ : W →ₗ[K] K × K :=
    { toFun := fun x ↦ (QuadraticMap.polar Q v x.1, QuadraticMap.polar Q w x.1)
      map_add' := fun x y ↦ Prod.ext (QuadraticMap.polar_add_right Q v x.1 y.1)
        (QuadraticMap.polar_add_right Q w x.1 y.1)
      map_smul' := fun c x ↦ Prod.ext (QuadraticMap.polar_smul_right Q c v x.1)
        (QuadraticMap.polar_smul_right Q c w x.1) }
  have hker_eq : (LinearMap.ker φ).map W.subtype = W ⊓ U := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z', hzW⟩, hker, rfl⟩
      refine ⟨hzW, mem_polarSubmodule_iff.mpr fun x hx ↦ ?_⟩
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
      have hvz : QuadraticMap.polar Q v z' = 0 := congrArg Prod.fst hker
      have hwz : QuadraticMap.polar Q w z' = 0 := congrArg Prod.snd hker
      simp [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, hvz, hwz]
    · rintro ⟨hzW, hzU⟩
      exact ⟨⟨z, hzW⟩, Prod.ext
        ((mem_polarSubmodule_iff.mp hzU) v (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩))
        ((mem_polarSubmodule_iff.mp hzU) w (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)), rfl⟩
  have hker_fin : Module.finrank K (LinearMap.ker φ) = Module.finrank K (W.comap U.subtype) := by
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker φ), hker_eq, inf_comm,
      ← Submodule.map_comap_subtype U W, Submodule.finrank_map_subtype_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrg_le : Module.finrank K (LinearMap.range φ) ≤ 2 := by
    simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
  refine ⟨by omega, fun h2eq ↦ ?_⟩
  have hrg_eq : Module.finrank K (LinearMap.range φ) = 2 := by omega
  have htop : LinearMap.range φ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrg_eq, Module.finrank_prod, Module.finrank_self])
  obtain ⟨x₁, hx₁⟩ :=
    (LinearMap.mem_range.mp (htop ▸ Submodule.mem_top : (1, 0) ∈ LinearMap.range φ))
  obtain ⟨x₂, hx₂⟩ :=
    (LinearMap.mem_range.mp (htop ▸ Submodule.mem_top : (0, 1) ∈ LinearMap.range φ))
  have hx₁v : QuadraticMap.polar Q v x₁.1 = 1 := congrArg Prod.fst hx₁
  have hx₁w : QuadraticMap.polar Q w x₁.1 = 0 := congrArg Prod.snd hx₁
  have hx₂v : QuadraticMap.polar Q v x₂.1 = 0 := congrArg Prod.fst hx₂
  have hx₂w : QuadraticMap.polar Q w x₂.1 = 1 := congrArg Prod.snd hx₂
  let u₁ : V := x₁.1 - w
  let u₂ : V := x₂.1 - v
  have hu₁U : u₁ ∈ U := mem_polarSubmodule_iff.mpr fun z hz ↦ by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
    simp [u₁, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_sub_right, QuadraticMap.polar_self, hwQ, hvw, hx₁v, hx₁w]
  have hQu₁ : Q u₁ = 0 := by
    rw [show u₁ = x₁.1 + (-1 : K) • w by simp [u₁, sub_eq_add_neg], QuadraticMap.map_add Q,
      Q.map_smul, hW.apply_eq_zero x₁.2, hwQ, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_comm Q x₁.1 w, hx₁w]
    simp
  have hpol12 : QuadraticMap.polar Q u₁ u₂ = -1 := by
    simp [u₁, u₂, QuadraticMap.polar_sub_left, QuadraticMap.polar_sub_right,
      hW.polar_eq_zero x₁.2 x₂.2, QuadraticMap.polar_comm Q x₁.1 v, hx₁v, hx₂w,
      QuadraticMap.polar_comm Q w v, hvw]
  have hu₁_not : (⟨u₁, hu₁U⟩ : U) ∉ W.comap U.subtype := fun hmem ↦ by
    have hmemW : u₁ ∈ W := hmem
    have h0 : QuadraticMap.polar Q u₁ u₂ = 0 := by
      simp [u₂, QuadraticMap.polar_sub_right, hW.polar_eq_zero hmemW x₂.2,
        QuadraticMap.polar_comm Q u₁ v,
        (mem_polarSubmodule_iff.mp hu₁U) v (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)]
    rw [hpol12] at h0
    exact neg_ne_zero.mpr one_ne_zero h0
  refine ⟨W.comap U.subtype ⊔ (K ∙ (⟨u₁, hu₁U⟩ : U)), ?_,
    Submodule.finrank_sup_span_singleton hu₁_not⟩
  rw [QuadraticMap.isTotallyIsotropic_iff]
  intro y hy
  obtain ⟨z, hz, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
  have hzu₁ : QuadraticMap.polar Q z.1 u₁ = 0 := by
    have hzW : (z : V) ∈ W := hz
    rw [show u₁ = x₁.1 - w from rfl, QuadraticMap.polar_sub_right, hW.polar_eq_zero hzW x₁.2,
      QuadraticMap.polar_comm Q z.1 w,
      (mem_polarSubmodule_iff.mp z.2) w (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩), sub_zero]
  change Q (z.1 + c • u₁) = 0
  rw [QuadraticMap.map_add Q, Q.map_smul, show Q (z : V) = 0 from hW.apply_eq_zero hz, hQu₁,
    QuadraticMap.polar_smul_right, hzu₁]
  simp

private lemma isEllipticQuadricForm_upper_bound_of_polar {Q : QuadraticForm K V} {v w : V}
    (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1)
    [FiniteDimensional K V] {r : ℕ}
    (hU_le : ∀ T : Submodule K (polarSubmodule Q (Submodule.span K {v, w})),
      (Q.restrict (polarSubmodule Q (Submodule.span K {v, w}))).IsTotallyIsotropic T →
      Module.finrank K T ≤ r)
    {W : Submodule K V} (hW : Q.IsTotallyIsotropic W) :
    Module.finrank K W ≤ r + 1 := by
  obtain ⟨hle2, h2⟩ := polar_pair_map_of_totallyIsotropic hwQ hvw hW
  have hWU_le :=
    hU_le (W.comap (polarSubmodule Q (Submodule.span K {v, w})).subtype) (hW.restrict _)
  rcases Nat.lt_or_eq_of_le hle2 with hlt | heq
  · omega
  · obtain ⟨T, hT, hTfin⟩ := h2 heq
    have := hU_le T hT
    omega

/-- **Hyperbolic splitting step for elliptic quadrics**: if `IsEllipticQuadricForm (r + 1) Q`
and `(v, w)` is a hyperbolic pair (`Q v = 0`, `Q w = 0`, `polar Q v w = 1`), then the restriction
of `Q` to `polarSubmodule Q (Submodule.span K {v, w})` is an elliptic quadric form of rank `r`. -/
theorem isEllipticQuadricForm_restrict_polarSubmodule_span_pair {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm (r + 1) Q) {v w : V}
    (hvQ : Q v = 0) (hwQ : Q w = 0) (hvw : QuadraticMap.polar Q v w = 1) :
    IsEllipticQuadricForm r (Q.restrict (polarSubmodule Q (Submodule.span K {v, w}))) := by
  have : FiniteDimensional K V := hQ.finiteDimensional
  have hcomp := isCompl_span_hyperbolicPair_polarSubmodule Q hvQ hwQ hvw
  have hdimU : Module.finrank K (polarSubmodule Q (Submodule.span K {v, w})) = 2 * r + 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
    rw [finrank_span_hyperbolicPair hvQ hwQ hvw, hQ.1] at hsum; omega
  have hkerU := ker_polarBilin_restrict_polarSubmodule_span_pair_eq_bot hQ.2.1 hvQ hwQ hvw
  have hleU : ∀ T : Submodule K (polarSubmodule Q (Submodule.span K {v, w})),
      (Q.restrict (polarSubmodule Q (Submodule.span K {v, w}))).IsTotallyIsotropic T →
      Module.finrank K T ≤ r :=
    fun T hT ↦ by
      have h1 := hQ.2.2.2 _ (totallyIsotropic_adjoin_span_pair_left hvQ hT)
      rw [finrank_adjoin_span_pair_left hvQ hwQ hvw T] at h1; omega
  obtain ⟨W₀, hW₀, hW₀dim⟩ := hQ.2.2.1
  obtain ⟨hle2, h2⟩ := polar_pair_map_of_totallyIsotropic hwQ hvw hW₀
  have hcomap_le :=
    hleU (W₀.comap (polarSubmodule Q (Submodule.span K {v, w})).subtype) (hW₀.restrict _)
  have hexU : ∃ T : Submodule K (polarSubmodule Q (Submodule.span K {v, w})),
      (Q.restrict (polarSubmodule Q (Submodule.span K {v, w}))).IsTotallyIsotropic T ∧
      Module.finrank K T = r := by
    by_cases h2eq :
        Module.finrank K W₀ =
          Module.finrank K (W₀.comap (polarSubmodule Q (Submodule.span K {v, w})).subtype) + 2
    · obtain ⟨T, hT, hTfin⟩ := h2 h2eq
      exact ⟨T, hT, by omega⟩
    · exact ⟨W₀.comap (polarSubmodule Q (Submodule.span K {v, w})).subtype, hW₀.restrict _,
        by omega⟩
  exact ⟨hdimU, hkerU, hexU, hleU⟩

/-- Conversely, the orthogonal product of `hyperbolicPlaneForm K` and an elliptic quadric form
of rank `r` is an elliptic quadric form of rank `r + 1`. -/
theorem isEllipticQuadricForm_hyperbolicPlaneForm_prod {W : Type*} [AddCommGroup W] [Module K W]
    {Q' : QuadraticForm K W} {r : ℕ} (hQ' : IsEllipticQuadricForm r Q') :
    IsEllipticQuadricForm (r + 1) ((hyperbolicPlaneForm K).prod Q') := by
  have : FiniteDimensional K W := hQ'.finiteDimensional
  let Q := (hyperbolicPlaneForm K).prod Q'
  let v : (K × K) × W := ((1, 0), 0)
  let w : (K × K) × W := ((0, 1), 0)
  have hvQ : Q v = 0 := by simp [Q, v]
  have hwQ : Q w = 0 := by simp [Q, w]
  have hvw : QuadraticMap.polar Q v w = 1 := by
    simp [Q, v, w, QuadraticMap.polar, QuadraticMap.prod_apply]
  let H := Submodule.span K {v, w}
  let U := polarSubmodule Q H
  have hU_eq : U = (⊥ : Submodule K (K × K)).prod (⊤ : Submodule K W) := by
    ext ⟨⟨a, b⟩, u⟩
    simp only [U, mem_polarSubmodule_iff, Submodule.mem_prod, Submodule.mem_bot,
      Submodule.mem_top, and_true]
    refine ⟨fun h ↦ ?_, fun h x hxH ↦ ?_⟩
    · rw [show (0 : K × K) = (0, 0) from rfl]
      refine Prod.ext ?_ ?_
      · have h' := h w (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
        simp only [Q, w, QuadraticMap.polar, QuadraticMap.prod_apply, hyperbolicPlaneForm_apply,
          Prod.fst_add, Prod.snd_add, map_zero, add_zero, zero_add, mul_one] at h'
        linear_combination h'
      · have h' := h v (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
        simp only [Q, v, QuadraticMap.polar, QuadraticMap.prod_apply, hyperbolicPlaneForm_apply,
          Prod.fst_add, Prod.snd_add, map_zero, add_zero, zero_add, one_mul] at h'
        linear_combination h'
    · rcases Prod.ext_iff.mp h with ⟨ha, hb⟩
      dsimp at ha hb
      subst ha hb
      obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hxH
      simp [Q, v, w, QuadraticMap.polar, QuadraticMap.prod_apply]
  let eU : Q'.IsometryEquiv (Q.restrict U) :=
    { toFun := fun u ↦ ⟨((0, 0), u), hU_eq ▸ ⟨rfl, trivial⟩⟩
      invFun := fun x ↦ x.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨ab, u⟩, hx⟩ ↦ Subtype.ext <| by
        rw [hU_eq] at hx; exact Prod.ext hx.1.symm rfl
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp) rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp) rfl)
      map_app' := fun u ↦ by simp [Q] }
  have hQU : IsEllipticQuadricForm r (Q.restrict U) :=
    (isEllipticQuadricForm_iff_of_isometryEquiv eU).mp hQ'
  have hdim : Module.finrank K ((K × K) × W) = 2 * (r + 1) + 2 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hQ'.1]; omega
  have hker : LinearMap.ker Q.polarBilin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ⟨⟨a, b⟩, u⟩ hx
    have hpol : ∀ x, QuadraticMap.polar Q ((a, b), u) x = 0 := fun x ↦ by
      simpa [QuadraticMap.polarBilin_apply_apply] using
        LinearMap.congr_fun (LinearMap.mem_ker.mp hx) x
    have ha : a = 0 := by
      have h0 := hpol ((0, 1), 0)
      simp only [Q, QuadraticMap.polar, QuadraticMap.prod_apply, hyperbolicPlaneForm_apply,
        Prod.fst_add, Prod.snd_add, map_zero, add_zero] at h0
      linear_combination h0
    have hb : b = 0 := by
      have h0 := hpol ((1, 0), 0)
      simp only [Q, QuadraticMap.polar, QuadraticMap.prod_apply, hyperbolicPlaneForm_apply,
        Prod.fst_add, Prod.snd_add, map_zero, add_zero] at h0
      linear_combination h0
    have hu : u ∈ LinearMap.ker Q'.polarBilin := by
      rw [LinearMap.mem_ker]; ext y
      simpa [Q, QuadraticMap.polar, QuadraticMap.prod_apply] using hpol ((0, 0), y)
    rw [hQ'.2.1, Submodule.mem_bot] at hu
    simp [ha, hb, hu]
  obtain ⟨T, hT, hTdim⟩ := hQU.2.2.1
  exact ⟨hdim, hker, ⟨_, totallyIsotropic_adjoin_span_pair_left hvQ hT,
    by rw [finrank_adjoin_span_pair_left hvQ hwQ hvw T, hTdim]⟩,
    fun W₀ hW₀ ↦ isEllipticQuadricForm_upper_bound_of_polar hwQ hvw hQU.2.2.2 hW₀⟩

private lemma sub_polar_smul_mem_polar_span_pair {Q : QuadraticForm K V}
    {W : Submodule K V} (hTI : Q.IsTotallyIsotropic W) {w f : V} (hwW : w ∈ W)
    (hwf : QuadraticMap.polar Q w f = 1) {v : V} (hv : v ∈ W) :
    v - QuadraticMap.polar Q f v • w ∈ polarSubmodule Q (Submodule.span K {w, f}) := by
  refine mem_polarSubmodule_iff.mpr fun x hx ↦ ?_
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
    hTI.apply_eq_zero hwW, hTI.polar_eq_zero hwW hv, QuadraticMap.polar_comm Q f w, hwf,
    smul_eq_mul, mul_zero, mul_one, zero_add]
  ring

private lemma finrank_comap_polar_span_pair_add_one [FiniteDimensional K V]
    {Q : QuadraticForm K V} {W : Submodule K V} (hTI : Q.IsTotallyIsotropic W) {w f : V}
    (hwW : w ∈ W) (hwf : QuadraticMap.polar Q w f = 1) :
    Module.finrank K (W.comap (polarSubmodule Q (Submodule.span K {w, f})).subtype) + 1 =
      Module.finrank K W := by
  set U := polarSubmodule Q (Submodule.span K {w, f})
  have hw0 : w ≠ 0 := fun h ↦ by
    rw [h, QuadraticMap.polar_zero_left] at hwf; exact one_ne_zero hwf.symm
  have hsup : (K ∙ w) ⊔ (U ⊓ W) = W := by
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem w W).mpr hwW) inf_le_right)
      fun v hv ↦ ?_
    rw [← add_sub_cancel (QuadraticMap.polar Q f v • w) v]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
      ⟨sub_polar_smul_mem_polar_span_pair hTI hwW hwf hv, W.sub_mem hv (W.smul_mem _ hwW)⟩
  have hinf : (K ∙ w) ⊓ (U ⊓ W) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hy, hyU, -⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hfc : QuadraticMap.polar Q f (c • w) = 0 :=
      (mem_polarSubmodule_iff.mp hyU) f (Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩)
    have hc : c = 0 := by
      simpa [QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q f w, hwf] using hfc
    simp [hc]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ w) (U ⊓ W)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hw0,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq] at h
  omega

private lemma maximal_comap_polar_span_pair {Q : QuadraticForm K V} {W : Submodule K V}
    (hW : Maximal Q.IsTotallyIsotropic W) {w f : V} (hwW : w ∈ W)
    (hwf : QuadraticMap.polar Q w f = 1) :
    Maximal (Q.restrict (polarSubmodule Q (Submodule.span K {w, f}))).IsTotallyIsotropic
      (W.comap (polarSubmodule Q (Submodule.span K {w, f})).subtype) := by
  let U := polarSubmodule Q (Submodule.span K {w, f})
  have hTI := hW.prop
  refine ⟨hTI.restrict U, fun T hT hle t ht ↦ ?_⟩
  have hT' : Q.IsTotallyIsotropic ((K ∙ w) ⊔ T.map U.subtype) := by
    refine QuadraticMap.isTotallyIsotropic_iff.mpr fun v hv ↦ ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hz
    have hws : QuadraticMap.polar Q w s.1 = 0 :=
      (mem_polarSubmodule_iff.mp s.2) w (Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
    rw [QuadraticMap.map_add Q, Q.map_smul, hTI.apply_eq_zero hwW,
      (QuadraticMap.isTotallyIsotropic_restrict_iff.mp hT).apply_eq_zero
        (Submodule.mem_map_of_mem hs), QuadraticMap.polar_smul_left, Submodule.coe_subtype, hws]
    simp
  have hWle : W ≤ (K ∙ w) ⊔ T.map U.subtype := fun v hv ↦ by
    rw [← add_sub_cancel (QuadraticMap.polar Q f v • w) v]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
      ⟨⟨_, sub_polar_smul_mem_polar_span_pair hTI hwW hwf hv⟩, hle ?_, rfl⟩
    exact W.sub_mem hv (W.smul_mem _ hwW)
  exact hW.2 hT' hWle (Submodule.mem_sup_right ⟨t, ht, rfl⟩)

private theorem maximal_isTotallyIsotropic_finrank_eq_aux (r : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V},
      IsEllipticQuadricForm r Q → ∀ {W : Submodule K V},
        Maximal Q.IsTotallyIsotropic W → Module.finrank K W = r := by
  induction r with
  | zero =>
    intro V _ _ Q hQ W hW
    have han := (isEllipticQuadricForm_zero_iff.mp hQ).2.2
    have hbot : W = ⊥ := (Submodule.eq_bot_iff W).mpr fun v hv ↦ han v (hW.prop.apply_eq_zero hv)
    rw [hbot, finrank_bot]
  | succ r ih =>
    intro V _ _ Q hQ W hW
    have : FiniteDimensional K V := hQ.finiteDimensional
    by_cases hbot : W = ⊥
    · exfalso
      have han : Q.Anisotropic :=
        QuadraticMap.maximal_isTotallyIsotropic_bot_iff.mp (hbot ▸ hW)
      obtain ⟨W₀, hW₀, hW₀dim⟩ := hQ.2.2.1
      obtain ⟨w₀, hw₀, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := W₀) (fun hb ↦ by rw [hb, finrank_bot] at hW₀dim; omega)
      exact hw₀ne (han w₀ (hW₀.apply_eq_zero hw₀))
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hvQ : Q v = 0 := hW.prop.apply_eq_zero hvW
      obtain ⟨w, hwQ, hvw⟩ := exists_isotropic_polar_eq_one_of_ker_eq_bot hQ.2.1 hv0 hvQ
      have hU := isEllipticQuadricForm_restrict_polarSubmodule_span_pair hQ hvQ hwQ hvw
      have hmax := maximal_comap_polar_span_pair hW hvW hvw
      have hfin := ih hU hmax
      rw [← finrank_comap_polar_span_pair_add_one hW.prop hvW hvw, hfin]

/-- **Characteristic-free Lam theorem for elliptic quadrics**: when `IsEllipticQuadricForm r Q`,
a subspace `W` is maximal totally isotropic if and only if it is totally isotropic of dimension
`r`. -/
theorem maximal_isTotallyIsotropic_iff_finrank_eq {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) {W : Submodule K V} :
    Maximal Q.IsTotallyIsotropic W ↔ Q.IsTotallyIsotropic W ∧ Module.finrank K W = r := by
  have : FiniteDimensional K V := hQ.finiteDimensional
  refine ⟨fun hW ↦ ⟨hW.prop, maximal_isTotallyIsotropic_finrank_eq_aux r hQ hW⟩,
    fun ⟨hW, hfin⟩ ↦ ⟨hW, fun U hU hle ↦ ?_⟩⟩
  exact (Submodule.eq_of_le_of_finrank_le hle (hfin ▸ hQ.2.2.2 U hU)).ge

/-- Every totally isotropic subspace of an elliptic quadric of rank `r` extends to a totally
isotropic subspace of dimension `r`. -/
theorem isTotallyIsotropic_exists_le_finrank_eq {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) {T : Submodule K V} (hT : Q.IsTotallyIsotropic T) :
    ∃ W : Submodule K V, T ≤ W ∧ Q.IsTotallyIsotropic W ∧ Module.finrank K W = r := by
  have : FiniteDimensional K V := hQ.finiteDimensional
  obtain ⟨W, hle, hW⟩ := exists_maximal_ge_of_wellFoundedGT _ T hT
  exact ⟨W, hle, hW.prop, (maximal_isTotallyIsotropic_iff_finrank_eq hQ).mp hW |>.2⟩

/-- A projective subspace `G : Projectivization.Subspace K V` is a *generator* of
`projectiveQuadric Q` if its underlying vector subspace `G.submodule` is maximal totally
isotropic for `Q`. -/
def IsQuadricGenerator (Q : QuadraticForm K V) (G : Projectivization.Subspace K V) : Prop :=
  Maximal Q.IsTotallyIsotropic G.submodule

/-- Definitional unfolding of `Papers.arxiv_2111_07350.IsQuadricGenerator`. -/
theorem isQuadricGenerator_def (Q : QuadraticForm K V) (G : Projectivization.Subspace K V) :
    IsQuadricGenerator Q G = Maximal Q.IsTotallyIsotropic G.submodule := rfl

/-- Characterization of `Papers.arxiv_2111_07350.IsQuadricGenerator`. -/
@[simp, grind =]
theorem isQuadricGenerator_iff {Q : QuadraticForm K V} {G : Projectivization.Subspace K V} :
    IsQuadricGenerator Q G ↔ Maximal Q.IsTotallyIsotropic G.submodule := Iff.rfl

/-- A projective subspace `G` lies in `projectiveQuadric Q` if and only if `G.submodule` is
totally isotropic for `Q`. -/
theorem subset_projectiveQuadric_iff_isTotallyIsotropic {Q : QuadraticForm K V}
    {G : Projectivization.Subspace K V} :
    (G : Set (ℙ K V)) ⊆ projectiveQuadric Q ↔ Q.IsTotallyIsotropic G.submodule := by
  rw [QuadraticMap.isTotallyIsotropic_iff]
  refine ⟨fun h v hv ↦ ?_, fun h p hp v hv ↦ h _ ?_⟩
  · by_cases hv0 : v = 0
    · simp [hv0]
    · exact (mk_mem_projectiveQuadric_iff hv0).mp (h ((Subspace.mem_submodule_iff G hv0).mp hv))
  · have hle : p.submodule ≤ G.submodule := by
      have hsp := Subspace.submodule.monotone
        (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hp))
      rw [Subspace.submodule_span_singleton] at hsp
      exact hsp
    exact hle hv

/-- When `IsEllipticQuadricForm r Q`, a projective subspace `G` is a generator if and only if
`(G : Set (ℙ K V)) ⊆ projectiveQuadric Q` and `Module.finrank K G.submodule = r`. -/
theorem isQuadricGenerator_iff_subset_and_finrank {r : ℕ} {Q : QuadraticForm K V}
    (hQ : IsEllipticQuadricForm r Q) {G : Projectivization.Subspace K V} :
    IsQuadricGenerator Q G ↔
      (G : Set (ℙ K V)) ⊆ projectiveQuadric Q ∧ Module.finrank K G.submodule = r := by
  rw [isQuadricGenerator_iff, maximal_isTotallyIsotropic_iff_finrank_eq hQ,
    subset_projectiveQuadric_iff_isTotallyIsotropic]

/-- For any generator `G` of an elliptic quadric `Q`, the quadric points in `polarSubspace Q G`
are precisely the points of `G`. -/
theorem polarSubspace_inter_quadric_eq_of_isQuadricGenerator {Q : QuadraticForm K V}
    {G : Projectivization.Subspace K V} (hG : IsQuadricGenerator Q G) :
    (polarSubspace Q G : Set (ℙ K V)) ∩ projectiveQuadric Q = (G : Set (ℙ K V)) := by
  have hTI : Q.IsTotallyIsotropic G.submodule := hG.prop
  ext P
  refine ⟨fun ⟨hPpol, hPQ⟩ ↦ ?_, fun hP ↦ ⟨?_, ?_⟩⟩
  · have hsup : Q.IsTotallyIsotropic (G.submodule ⊔ P.submodule) := by
      rw [QuadraticMap.isTotallyIsotropic_iff]
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
      have huv : QuadraticMap.polar Q u v = 0 := by
        have hvpol : v ∈ polarSubmodule Q G.submodule := by
          rw [← submodule_polarSubspace]
          have hsp := Subspace.submodule.monotone
            (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hPpol))
          rw [Subspace.submodule_span_singleton] at hsp
          exact hsp hv
        exact (mem_polarSubmodule_iff.mp hvpol) u hu
      rw [QuadraticMap.map_add Q, hTI.apply_eq_zero hu, mem_projectiveQuadric_iff.mp hPQ v hv, huv]
      simp
    have hle : G.submodule ⊔ P.submodule = G.submodule :=
      le_antisymm (hG.2 hsup le_sup_left) le_sup_left
    rw [← P.mk_rep]
    exact (Subspace.mem_submodule_iff G P.rep_ne_zero).mp
      (hle ▸ Submodule.mem_sup_right (P.submodule_eq ▸ Submodule.mem_span_singleton_self P.rep))
  · refine mem_polarSubspace_iff.mpr fun R hR u hu v hv ↦ hTI.polar_eq_zero ?_ ?_
    · have hsp := Subspace.submodule.monotone
        (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hR))
      rw [Subspace.submodule_span_singleton] at hsp
      exact hsp hu
    · have hsp := Subspace.submodule.monotone
        (Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hP))
      rw [Subspace.submodule_span_singleton] at hsp
      exact hsp hv
  · exact subset_projectiveQuadric_iff_isTotallyIsotropic.mpr hTI hP

end HyperbolicSplitting

/-! ### 3. Standard coordinate model `stdEllipticQuadricForm` -/

section StandardModel

section CommRing

variable {K : Type*} [CommRing K]

/-- Standard coordinate form of an elliptic quadric $Q^-(2r+1, K)$ on `Fin (2 * r + 2) → K`:
`∑ i : Fin r, x (2i) * x (2i + 1) + anisoBinaryForm α β (x (2r), x (2r + 1))`. -/
def stdEllipticQuadricForm (r : ℕ) (α β : K) : QuadraticForm K (Fin (2 * r + 2) → K) :=
  (∑ i : Fin r,
    LinearMap.BilinMap.toQuadraticMap
      ((LinearMap.mul K K).compl₁₂
        (LinearMap.proj (⟨2 * i.1, by omega⟩ : Fin (2 * r + 2)))
        (LinearMap.proj (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * r + 2))))) +
  (anisoBinaryForm α β).comp
    ((LinearMap.proj (⟨2 * r, by omega⟩ : Fin (2 * r + 2))).prod
      (LinearMap.proj (⟨2 * r + 1, by omega⟩ : Fin (2 * r + 2))))

/-- Definitional unfolding of `Papers.arxiv_2111_07350.stdEllipticQuadricForm`. -/
theorem stdEllipticQuadricForm_def (r : ℕ) (α β : K) :
    stdEllipticQuadricForm r α β =
      (∑ i : Fin r,
        LinearMap.BilinMap.toQuadraticMap
          ((LinearMap.mul K K).compl₁₂
            (LinearMap.proj (⟨2 * i.1, by omega⟩ : Fin (2 * r + 2)))
            (LinearMap.proj (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * r + 2))))) +
      (anisoBinaryForm α β).comp
        ((LinearMap.proj (⟨2 * r, by omega⟩ : Fin (2 * r + 2))).prod
          (LinearMap.proj (⟨2 * r + 1, by omega⟩ : Fin (2 * r + 2)))) := rfl

/-- Evaluating `stdEllipticQuadricForm r α β` at `x : Fin (2 * r + 2) → K`. -/
@[simp, grind =]
theorem stdEllipticQuadricForm_apply (r : ℕ) (α β : K) (x : Fin (2 * r + 2) → K) :
    stdEllipticQuadricForm r α β x =
      (∑ i : Fin r, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩) +
      anisoBinaryForm α β (x ⟨2 * r, by omega⟩, x ⟨2 * r + 1, by omega⟩) := by
  simp [stdEllipticQuadricForm_def]

end CommRing

section FieldModel

variable {K : Type*} [Field K]

private lemma ker_polarBilin_anisoBinaryForm_eq_bot {α β : K} (hdisc : 4 * α + β ^ 2 ≠ 0) :
    LinearMap.ker (anisoBinaryForm α β).polarBilin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ⟨z, t⟩ hx
  have hpol : ∀ y : K × K, QuadraticMap.polar (anisoBinaryForm α β) (z, t) y = 0 := fun y ↦ by
    simpa [QuadraticMap.polarBilin_apply_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  have hz_eq : -β * t - 2 * α * z = 0 := by
    have hv := hpol (1, 0); rw [polar_anisoBinaryForm] at hv; linear_combination hv
  have ht_eq : 2 * t - β * z = 0 := by
    have hv := hpol (0, 1); rw [polar_anisoBinaryForm] at hv; linear_combination hv
  have hz : z = 0 := (mul_eq_zero.mp (show (4 * α + β ^ 2) * z = 0 by
    linear_combination -2 * hz_eq - β * ht_eq)).resolve_left hdisc
  have ht : t = 0 := (mul_eq_zero.mp (show (4 * α + β ^ 2) * t = 0 by
    linear_combination -β * hz_eq + 2 * α * ht_eq)).resolve_left hdisc
  exact Prod.ext hz ht

private noncomputable def stdEllipticZeroEquiv (α β : K) :
    (anisoBinaryForm α β).IsometryEquiv (stdEllipticQuadricForm 0 α β) where
  toFun p := ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  map_app' p := by simp

private noncomputable def stdEllipticSuccEquiv (r : ℕ) (α β : K) :
    ((hyperbolicPlaneForm K).prod (stdEllipticQuadricForm r α β)).IsometryEquiv
      (stdEllipticQuadricForm (r + 1) α β) where
  toFun p := fun i ↦
    if hi0 : i.1 = 0 then p.1.1
    else if hi1 : i.1 = 1 then p.1.2
    else p.2 ⟨i.1 - 2, by omega⟩
  invFun x := ((x ⟨0, by omega⟩, x ⟨1, by omega⟩), fun j ↦ x ⟨j.1 + 2, by omega⟩)
  left_inv p := by rcases p with ⟨⟨a, b⟩, y⟩; exact Prod.ext rfl (by ext j; simp)
  right_inv x := by ext i; rcases i with ⟨_ | _ | k, hk⟩ <;> simp
  map_add' p q := by ext i; rcases i with ⟨_ | _ | k, hk⟩ <;> simp
  map_smul' c p := by ext i; rcases i with ⟨_ | _ | k, hk⟩ <;> simp
  map_app' p := by
    simp only [QuadraticMap.prod_apply, hyperbolicPlaneForm_apply, stdEllipticQuadricForm_apply]
    rw [Fin.sum_univ_succ, add_assoc]
    refine congrArg₂ (· + ·) (by simp) (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [show ¬ 2 * i.succ.1 = 0 by dsimp; omega,
        show ¬ 2 * i.succ.1 = 1 by dsimp; omega, show ¬ 2 * i.succ.1 + 1 = 0 by omega,
        show ¬ 2 * i.succ.1 + 1 = 1 by dsimp; omega, ↓reduceDIte]
      have h0 : (⟨2 * i.succ.1 - 2, by omega⟩ : Fin (2 * r + 2)) = ⟨2 * i.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h1 : (⟨2 * i.succ.1 + 1 - 2, by omega⟩ : Fin (2 * r + 2)) =
          ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h0, h1]
    · split_ifs <;> try (exfalso; omega)
      have h0 : (⟨2 * (r + 1) - 2, by omega⟩ : Fin (2 * r + 2)) = ⟨2 * r, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h1 : (⟨2 * (r + 1) + 1 - 2, by omega⟩ : Fin (2 * r + 2)) = ⟨2 * r + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h0, h1]

/-- `stdEllipticQuadricForm r α β` is an elliptic quadric form of rank `r` whenever
`4 * α + β ^ 2 ≠ 0` and `anisoBinaryForm α β` is anisotropic. -/
theorem isEllipticQuadricForm_stdEllipticQuadricForm (r : ℕ) {α β : K}
    (hdisc : 4 * α + β ^ 2 ≠ 0) (han : (anisoBinaryForm α β).Anisotropic) :
    IsEllipticQuadricForm r (stdEllipticQuadricForm r α β) := by
  induction r with
  | zero =>
    rw [← isEllipticQuadricForm_iff_of_isometryEquiv (stdEllipticZeroEquiv α β),
      isEllipticQuadricForm_zero_iff]
    exact ⟨by rw [Module.finrank_prod, Module.finrank_self],
      ker_polarBilin_anisoBinaryForm_eq_bot hdisc, han⟩
  | succ r ih =>
    rw [← isEllipticQuadricForm_iff_of_isometryEquiv (stdEllipticSuccEquiv r α β)]
    exact isEllipticQuadricForm_hyperbolicPlaneForm_prod ih

/-- Over every finite field `F` and every rank `r : ℕ`, there exist `α, β : F` with
`X ^ 2 - C β * X - C α` irreducible such that `stdEllipticQuadricForm r α β` is an elliptic
quadric form of rank `r`. -/
theorem exists_stdEllipticQuadricForm (F : Type*) [Field F] [Finite F] (r : ℕ) :
    ∃ α β : F, Irreducible (X ^ 2 - C β * X - C α) ∧
      IsEllipticQuadricForm r (stdEllipticQuadricForm r α β) := by
  obtain ⟨g, hg_monic, hg_irr, hg_deg⟩ :=
    TauCeti.exists_monic_irreducible_natDegree_eq F 2 (by decide)
  let β : F := -g.coeff 1
  let α : F := -g.coeff 0
  have hg_eq : g = X ^ 2 - C β * X - C α := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [α]
    · simp [β]
    · have h2 : g.coeff 2 = 1 := by rw [← hg_deg]; exact hg_monic
      simp [h2]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 3)]
  have hirr : Irreducible (X ^ 2 - C β * X - C α) := hg_eq ▸ hg_irr
  have hdisc : 4 * α + β ^ 2 ≠ 0 := by
    by_cases h2 : (2 : F) = 0
    · intro h0
      have hβ2 : β ^ 2 = 0 := by linear_combination h0 - 2 * α * h2
      have hβ : β = 0 := sq_eq_zero_iff.mp hβ2
      let sqMap : F → F := fun x ↦ x ^ 2
      have hsq_inj : Function.Injective sqMap := fun x y hxy ↦ by
        have hsub : (x - y) ^ 2 = 0 := by linear_combination hxy - x * y * h2 + y ^ 2 * h2
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
      have hsq_surj : Function.Surjective sqMap := Finite.injective_iff_surjective.mp hsq_inj
      obtain ⟨a, ha⟩ := hsq_surj α
      have hfac : X ^ 2 - C β * X - C α = (X - C a) * (X - C a) := by
        rw [hβ, ← show a ^ 2 = α from ha]
        simp only [map_zero, zero_mul, sub_zero]
        have hC2 : (C (2 : F) : F[X]) = 0 := by rw [h2, map_zero]
        have heq : X ^ 2 - C (a ^ 2) =
            (X - C a) * (X - C a) + C (2 : F) * (X * C a - C (a ^ 2)) := by
          simp only [map_ofNat, map_pow]; ring
        rw [heq, hC2, zero_mul, add_zero]
      rcases hirr.isUnit_or_isUnit hfac with hu | hu <;>
        · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
          simp at hd
    · let inst2 : Invertible (2 : F) := invertibleOfNonzero h2
      exact four_mul_add_sq_ne_zero_of_irreducible hirr
  exact ⟨α, β, hirr, isEllipticQuadricForm_stdEllipticQuadricForm r hdisc
    (anisotropic_anisoBinaryForm_of_irreducible hirr)⟩

/-- Concrete characteristic-`2` elliptic quadric $Q^-(3, 2)$ given by
`stdEllipticQuadricForm 1 1 1` over `ZMod 2`. -/
theorem isEllipticQuadricForm_stdEllipticQuadricForm_zmod_two :
    IsEllipticQuadricForm 1 (stdEllipticQuadricForm (K := ZMod 2) 1 1 1) := by
  have hirr : Irreducible (X ^ 2 - C (1 : ZMod 2) * X - C 1) := by
    set p : (ZMod 2)[X] := X ^ 2 - C (1 : ZMod 2) * X - C 1
    have hdeg : p.natDegree = 2 := by
      rw [show p = X ^ 2 + (-C (1 : ZMod 2) * X - C 1) by ring,
        natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · rw [natDegree_X_pow 2]
        refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (by simp))
        rw [← C_neg]; exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
    have hne : p ≠ 0 := fun h ↦ by simp [h] at hdeg
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun u v huv ↦ ?_⟩
    have hu0 : u ≠ 0 := fun h ↦ hne (by simp [huv, h])
    have hv0 : v ≠ 0 := fun h ↦ hne (by simp [huv, h])
    have hsum : u.natDegree + v.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg]
    by_cases hu : u.natDegree = 0
    · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hu0, hu]; rfl))
    · by_cases hv : v.natDegree = 0
      · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hv0, hv]; rfl))
      · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hu0, show u.natDegree = 1 by omega]; rfl)
        have hpr : p.IsRoot r := by rw [Polynomial.IsRoot.def, huv, eval_mul, hr, zero_mul]
        simp only [Polynomial.IsRoot.def, p, eval_sub, eval_pow, eval_mul, eval_X, eval_C] at hpr
        fin_cases r <;> exact absurd hpr (by decide)
  exact isEllipticQuadricForm_stdEllipticQuadricForm 1 (by decide)
    (anisotropic_anisoBinaryForm_of_irreducible hirr)

/-- Concrete characteristic-`2` self-orthogonality witness on $Q^-(3, 2)$: there exists an
external point `P ∉ projectiveQuadric (stdEllipticQuadricForm 1 1 1)` such that
`P ∈ pointPolarHyperplane (stdEllipticQuadricForm 1 1 1) P`. -/
theorem exists_mem_pointPolarHyperplane_self_notMem_zmod_two :
    ∃ P : ℙ (ZMod 2) (Fin 4 → ZMod 2),
      P ∈ pointPolarHyperplane (stdEllipticQuadricForm 1 1 1) P ∧
      P ∉ projectiveQuadric (stdEllipticQuadricForm 1 1 1) := by
  let P : ℙ (ZMod 2) (Fin 4 → ZMod 2) :=
    mk (ZMod 2) ![0, 0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 2))
  refine ⟨P, mem_pointPolarHyperplane_self_of_two_eq_zero (by decide) P, ?_⟩
  rw [mk_mem_projectiveQuadric_iff, stdEllipticQuadricForm_apply]
  decide

end FieldModel

end StandardModel

end Papers.arxiv_2111_07350
