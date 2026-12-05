module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tori Braun, James Carzon, Jenna Gorham,
   Kelly Jabbusch, "Classifying toric 3-fold codes of dimensions 4 and 5", arXiv:2103.16763,
   https://arxiv.org/abs/2103.16763. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2103_16763.Dim5Polytope32Char

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of $P^{(3,2)}(s, t)$ Toric Codes (`sec. 4.2`, Proposition 3 Repaired)

This module proves the unimodular $\mathrm{AGL}(3, \mathbb{Z})$ symmetry group, boundary torus
inversion, and complete `iff` monomial-equivalence classification of $5$-dimensional toric codes on
$P^{(3,2)}(s, t)$ from Section 4.2 of Braun, Carzon, Gorham, and Jabbusch
(*Classifying toric 3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`, `manuscript.tex`,
lines 696–712):

* **Unimodular $\mathrm{AGL}(3, \mathbb{Z})$ symmetries and boundary torus inversion**:
  - `affineGLEquiv_polytope32_swap`, `affineGLEquiv_polytope32_neg_sum`,
    `affineGLEquiv_polytope32_neg`: generators of the $12$-element $S_3 \times S_2$ unimodular
    affine symmetry group acting on $(s, t)$.
  - `isMonomialEquivalent_polytope32_antiDiag_inv`: explicit torus automorphism equating
    $C_{P^{(3,2)}(a, -a)}$ and $C_{P^{(3,2)}(a', -a')}$ whenever $(q - 1) \mid (a a' + 1)$.
* **Sharp Repaired Proposition 4.2.3 & Counterexamples (Erratum 3)**:
  - `isMonomialEquivalent_polytope32_iff`: full `iff` classification of
    $C_{P^{(3,2)}(s, t)} \sim C_{P^{(3,2)}(s', t')}$ via `Polytope32ModEquiv (q - 1) s t s' t'`.
  - `isMonomialEquivalent_polytope32_iff_s3s2Orbit`: collapse to the $12$-element
    `Polytope32S3S2Orbit` off the modular boundary lines $s \equiv 0$, $t \equiv 0$,
    $s + t \equiv 0 \pmod{q - 1}$.
  - `not_paper_prop_523_zmod13`, `isMonomialEquivalent_polytope32_inbox_zmod13`,
    `not_paper_prop_523_inbox_zmod13`, `not_s3s2Orbit_polytope32_card8`: counterexamples over
    $\mathbb{F}_{13}$ (including in-box $(1, 3)$ vs $(3, 8)$ in $[0, 11]^3$) and over
    $\mathbb{F}_8$ (in-box $(2, 5)$ vs $(3, 4)$ in $[0, 6]^3$).
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

open TauCeti

/-! ### 1. Modular orbit predicates -/

section OrbitDefs

/-- Componentwise congruence $(a, b) \equiv (c, d) \pmod m$ of integer pairs. -/
def ModPairCongr (m : ℕ) (a b c d : ℤ) : Prop :=
  (m : ℤ) ∣ (a - c) ∧ (m : ℤ) ∣ (b - d)

theorem modPairCongr_def (m : ℕ) (a b c d : ℤ) :
    ModPairCongr m a b c d = ((m : ℤ) ∣ (a - c) ∧ (m : ℤ) ∣ (b - d)) := rfl

instance instDecidableModPairCongr (m : ℕ) (a b c d : ℤ) :
    Decidable (ModPairCongr m a b c d) :=
  inferInstanceAs (Decidable ((m : ℤ) ∣ (a - c) ∧ (m : ℤ) ∣ (b - d)))

theorem ModPairCongr.refl (m : ℕ) (a b : ℤ) : ModPairCongr m a b a b :=
  ⟨by simp, by simp⟩

theorem ModPairCongr.symm {m : ℕ} {a b c d : ℤ} (h : ModPairCongr m a b c d) :
    ModPairCongr m c d a b :=
  ⟨by simpa [neg_sub] using h.1.neg_right, by simpa [neg_sub] using h.2.neg_right⟩

theorem ModPairCongr.trans {m : ℕ} {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (h12 : ModPairCongr m a₁ b₁ a₂ b₂) (h23 : ModPairCongr m a₂ b₂ a₃ b₃) :
    ModPairCongr m a₁ b₁ a₃ b₃ :=
  ⟨by rw [show a₁ - a₃ = (a₁ - a₂) + (a₂ - a₃) by ring]; exact dvd_add h12.1 h23.1,
   by rw [show b₁ - b₃ = (b₁ - b₂) + (b₂ - b₃) by ring]; exact dvd_add h12.2 h23.2⟩

/-- Membership of $(s', t') \bmod m$ in the $12$-element $S_3 \times S_2$ unimodular symmetry orbit
$\{\pm(s, t), \pm(t, s), \pm(s, -s - t), \pm(-s - t, s), \pm(t, -s - t), \pm(-s - t, t)\} \pmod m$
of $P^{(3,2)}(s, t)$. -/
def Polytope32S3S2Orbit (m : ℕ) (s t s' t' : ℤ) : Prop :=
  ModPairCongr m s' t' s t ∨ ModPairCongr m s' t' (-s) (-t) ∨
  ModPairCongr m s' t' t s ∨ ModPairCongr m s' t' (-t) (-s) ∨
  ModPairCongr m s' t' s (-s - t) ∨ ModPairCongr m s' t' (-s) (s + t) ∨
  ModPairCongr m s' t' (-s - t) s ∨ ModPairCongr m s' t' (s + t) (-s) ∨
  ModPairCongr m s' t' t (-s - t) ∨ ModPairCongr m s' t' (-t) (s + t) ∨
  ModPairCongr m s' t' (-s - t) t ∨ ModPairCongr m s' t' (s + t) (-t)

theorem polytope32S3S2Orbit_def (m : ℕ) (s t s' t' : ℤ) :
    Polytope32S3S2Orbit m s t s' t' =
      (ModPairCongr m s' t' s t ∨ ModPairCongr m s' t' (-s) (-t) ∨
       ModPairCongr m s' t' t s ∨ ModPairCongr m s' t' (-t) (-s) ∨
       ModPairCongr m s' t' s (-s - t) ∨ ModPairCongr m s' t' (-s) (s + t) ∨
       ModPairCongr m s' t' (-s - t) s ∨ ModPairCongr m s' t' (s + t) (-s) ∨
       ModPairCongr m s' t' t (-s - t) ∨ ModPairCongr m s' t' (-t) (s + t) ∨
       ModPairCongr m s' t' (-s - t) t ∨ ModPairCongr m s' t' (s + t) (-t)) := rfl

instance instDecidablePolytope32S3S2Orbit (m : ℕ) (s t s' t' : ℤ) :
    Decidable (Polytope32S3S2Orbit m s t s' t') := by
  unfold Polytope32S3S2Orbit; infer_instance

theorem Polytope32S3S2Orbit.refl (m : ℕ) (s t : ℤ) : Polytope32S3S2Orbit m s t s t :=
  Or.inl (ModPairCongr.refl m s t)

theorem Polytope32S3S2Orbit.symm {m : ℕ} {s t s' t' : ℤ}
    (h : Polytope32S3S2Orbit m s t s' t') : Polytope32S3S2Orbit m s' t' s t := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- 1 -> 1: `(s, t)`
    exact Or.inl (ModPairCongr.symm ⟨h1, h2⟩)
  · -- 2 -> 2: `(-s, -t)`
    refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · rw [show s - -s' = s' - -s by ring]; exact h1
    · rw [show t - -t' = t' - -t by ring]; exact h2
  · -- 3 -> 3: `(t, s)`
    refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · simpa [neg_sub] using h2.neg_right
    · simpa [neg_sub] using h1.neg_right
  · -- 4 -> 4: `(-t, -s)`
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
    · rw [show s - -t' = t' - -s by ring]; exact h2
    · rw [show t - -s' = s' - -t by ring]; exact h1
  · -- 5 -> 5: `(s, -s - t)`
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))
    · simpa [neg_sub] using h1.neg_right
    · rw [show t - (-s' - t') = (s' - s) + (t' - (-s - t)) by ring]; exact dvd_add h1 h2
  · -- 6 -> 6: `(-s, s + t)`
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))))
    · rw [show s - -s' = s' - -s by ring]; exact h1
    · rw [show t - (s' + t') = -((s' - -s) + (t' - (s + t))) by ring]
      exact (dvd_add h1 h2).neg_right
  · -- 7 -> 9: `(-s - t, s)` -> `(t', -s' - t')`
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))))))
    · simpa [neg_sub] using h2.neg_right
    · rw [show t - (-s' - t') = (s' - (-s - t)) + (t' - s) by ring]; exact dvd_add h1 h2
  · -- 8 -> 10: `(s + t, -s)` -> `(-t', s' + t')`
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨?_, ?_⟩)))))))))
    · rw [show s - -t' = t' - -s by ring]; exact h2
    · rw [show t - (s' + t') = -((s' - (s + t)) + (t' - -s)) by ring]
      exact (dvd_add h1 h2).neg_right
  · -- 9 -> 7: `(t, -s - t)` -> `(-s' - t', s')`
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))))
    · rw [show s - (-s' - t') = (s' - t) + (t' - (-s - t)) by ring]; exact dvd_add h1 h2
    · simpa [neg_sub] using h1.neg_right
  · -- 10 -> 8: `(-t, s + t)` -> `(s' + t', -s')`
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))))))
    · rw [show s - (s' + t') = -((s' - -t) + (t' - (s + t))) by ring]
      exact (dvd_add h1 h2).neg_right
    · rw [show t - -s' = s' - -t by ring]; exact h1
  · -- 11 -> 11: `(-s - t, t)`
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))))))))
    · rw [show s - (-s' - t') = (s' - (-s - t)) + (t' - t) by ring]; exact dvd_add h1 h2
    · simpa [neg_sub] using h2.neg_right
  · -- 12 -> 12: `(s + t, -t)`
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))))))))
    · rw [show s - (s' + t') = -((s' - (s + t)) + (t' - -t)) by ring]
      exact (dvd_add h1 h2).neg_right
    · rw [show t - -t' = t' - -t by ring]; exact h2

/-- Full modular equivalence relation classifying $C_{P^{(3,2)}(s, t)} \sim C_{P^{(3,2)}(s', t')}$
over $\mathbb{F}_q$ ($m = q - 1$): either $(s', t')$ lies in the $12$-element $S_3 \times S_2$
unimodular symmetry orbit of $(s, t)$ modulo $m$, or both $(s, t)$ and $(s', t')$ lie in the
$S_3 \times S_2$ orbits of anti-diagonal boundary pairs $(a, -a)$ and $(a', -a')$ satisfying
$a a' \equiv -1 \pmod m$. -/
def Polytope32ModEquiv (m : ℕ) (s t s' t' : ℤ) : Prop :=
  Polytope32S3S2Orbit m s t s' t' ∨
  ∃ a a' : ℤ, Polytope32S3S2Orbit m s t a (-a) ∧
    Polytope32S3S2Orbit m s' t' a' (-a') ∧ (m : ℤ) ∣ (a * a' + 1)

theorem polytope32ModEquiv_def (m : ℕ) (s t s' t' : ℤ) :
    Polytope32ModEquiv m s t s' t' =
      (Polytope32S3S2Orbit m s t s' t' ∨
       ∃ a a' : ℤ, Polytope32S3S2Orbit m s t a (-a) ∧
         Polytope32S3S2Orbit m s' t' a' (-a') ∧ (m : ℤ) ∣ (a * a' + 1)) := rfl

theorem Polytope32ModEquiv.refl (m : ℕ) (s t : ℤ) : Polytope32ModEquiv m s t s t :=
  Or.inl (Polytope32S3S2Orbit.refl m s t)

end OrbitDefs

/-! ### 2. Unimodular $\mathrm{AGL}(3, \mathbb{Z})$ symmetries and sufficiency -/

section Sufficiency

/-- Unimodular swap symmetry: $\begin{pmatrix} 0 & 1 & 0 \\ 1 & 0 & 0 \\ 0 & 0 & 1 \end{pmatrix}
\in \mathrm{GL}(3, \mathbb{Z})$ maps $P^{(3,2)}(s, t)$ onto $P^{(3,2)}(t, s)$. -/
theorem affineGLEquiv_polytope32_swap (s t : ℤ) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ),
      polytope32Vertices t s =
        (polytope32Vertices s t).image fun p ↦
          Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) p + v := by
  classical
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  have h1 : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  let A : Matrix.GeneralLinearGroup (Fin 3) ℤ := ⟨M, M, h1, h1⟩
  refine ⟨A, 0, ?_⟩
  have hp0 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 0] + 0 = ![0, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp1 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![1, 0, 0] + 0 = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp2 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 1, 0] + 0 = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp3 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 1] + 0 = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp4 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![s, t, 1] + 0 = ![t, s, 1] := by
    ext i; fin_cases i <;> simp [A, M]
  simp only [polytope32Vertices_def, Finset.image_insert, Finset.image_singleton,
    hp0, hp1, hp2, hp3, hp4]
  ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Unimodular shear-reflection symmetry: $(x, y, z) \mapsto (1 - x - y - z, y, z)$ in
$\mathrm{AGL}(3, \mathbb{Z})$ swaps $(0, 0, 0)$ and $(1, 0, 0)$, fixes $(0, 1, 0)$ and
$(0, 0, 1)$, and maps $P^{(3,2)}(s, t)$ onto $P^{(3,2)}(-s - t, t)$. -/
theorem affineGLEquiv_polytope32_neg_sum (s t : ℤ) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ),
      polytope32Vertices (-s - t) t =
        (polytope32Vertices s t).image fun p ↦
          Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) p + v := by
  classical
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![-1, -1, -1; 0, 1, 0; 0, 0, 1]
  have h1 : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  let A : Matrix.GeneralLinearGroup (Fin 3) ℤ := ⟨M, M, h1, h1⟩
  refine ⟨A, ![1, 0, 0], ?_⟩
  have hp0 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 0] + ![1, 0, 0] = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp1 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![1, 0, 0] + ![1, 0, 0] = ![0, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp2 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 1, 0] + ![1, 0, 0] = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp3 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 1] + ![1, 0, 0] = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp4 :
      Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![s, t, 1] + ![1, 0, 0] = ![-s - t, t, 1] := by
    ext i; fin_cases i
    · simp [A, M]; ring
    · simp [A, M]
    · simp [A, M]
  simp only [polytope32Vertices_def, Finset.image_insert, Finset.image_singleton,
    hp0, hp1, hp2, hp3, hp4]
  ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Unimodular sign-shear symmetry: $(x, y, z) \mapsto (x - s z, y - t z, z)$ in
$\mathrm{SL}(3, \mathbb{Z})$ fixes the base simplex $z = 0$ pointwise and maps
$P^{(3,2)}(s, t)$ onto $P^{(3,2)}(-s, -t)$. -/
theorem affineGLEquiv_polytope32_neg (s t : ℤ) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ),
      polytope32Vertices (-s) (-t) =
        (polytope32Vertices s t).image fun p ↦
          Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) p + v := by
  classical
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, -s; 0, 1, -t; 0, 0, 1]
  let Minv : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, s; 0, 1, t; 0, 0, 1]
  have h1 : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : Minv * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_three]
  let A : Matrix.GeneralLinearGroup (Fin 3) ℤ := ⟨M, Minv, h1, h2⟩
  refine ⟨A, 0, ?_⟩
  have hp0 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 0] + 0 = ![0, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp1 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![1, 0, 0] + 0 = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp2 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 1, 0] + 0 = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp3 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![0, 0, 1] + 0 = ![-s, -t, 1] := by
    ext i; fin_cases i <;> simp [A, M]
  have hp4 : Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℤ) ![s, t, 1] + 0 = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [A, M]
  simp only [polytope32Vertices_def, Finset.image_insert, Finset.image_singleton,
    hp0, hp1, hp2, hp3, hp4]
  ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma isMonomialEquivalent_polytope32_swap_exact (F : Type*) [Field F]
    (s t : ℤ) :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices s t))
      (toricCode F (polytope32Vertices t s)) := by
  obtain ⟨A, v, hS⟩ := affineGLEquiv_polytope32_swap s t
  exact isMonomialEquivalent_toricCode_of_affine_gl (F := F) A v _ _ hS

private lemma isMonomialEquivalent_polytope32_neg_sum_exact (F : Type*) [Field F]
    (s t : ℤ) :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices s t))
      (toricCode F (polytope32Vertices (-s - t) t)) := by
  obtain ⟨A, v, hS⟩ := affineGLEquiv_polytope32_neg_sum s t
  exact isMonomialEquivalent_toricCode_of_affine_gl (F := F) A v _ _ hS

private lemma isMonomialEquivalent_polytope32_neg_exact (F : Type*) [Field F]
    (s t : ℤ) :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices s t))
      (toricCode F (polytope32Vertices (-s) (-t))) := by
  obtain ⟨A, v, hS⟩ := affineGLEquiv_polytope32_neg s t
  exact isMonomialEquivalent_toricCode_of_affine_gl (F := F) A v _ _ hS

private lemma zpow_eq_of_q_sub_one_dvd {F : Type*} [Field F] [Fintype F]
    {a b : ℤ} (hdvd : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ (a - b)) (x : Fˣ) :
    x ^ a = x ^ b := by
  classical
  obtain ⟨k, hk⟩ := hdvd
  have ha : a = b + ((Fintype.card F - 1 : ℕ) : ℤ) * k := by linarith
  rw [ha, _root_.zpow_add, _root_.zpow_mul, _root_.zpow_natCast, ← Fintype.card_units,
    pow_card_eq_one, one_zpow, mul_one]

/-- Exponent reduction modulo $q - 1$ preserves the toric code $C_{P^{(3,2)}(s, t)}$ up to
column permutation (in fact, produces identical generator matrices) whenever
$(s, t) \ne (0, 0)$ and $(s', t') \ne (0, 0)$. -/
theorem isMonomialEquivalent_polytope32_of_mod (F : Type*) [Field F] [Fintype F]
    {s t s' t' : ℤ}
    (hst : ¬ (s = 0 ∧ t = 0)) (hst' : ¬ (s' = 0 ∧ t' = 0))
    (hs : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ (s - s'))
    (ht : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ (t - t')) :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices s t))
      (toricCode F (polytope32Vertices s' t')) := by
  classical
  let σ : polytope32Vertices s t ≃ polytope32Vertices s' t' :=
    (polytope32FinEquiv hst).symm.trans (polytope32FinEquiv hst')
  refine isMonomialEquivalent_toricCode_of_row_equiv (fun _ ↦ 1) (Equiv.refl _) σ fun p x ↦ ?_
  obtain ⟨i, rfl⟩ := (polytope32FinEquiv hst).surjective p
  have hσ : (σ (polytope32FinEquiv hst i)).1 = polytope32Pt s' t' i := by
    simp [σ]
  rw [hσ, polytope32FinEquiv_val, Units.val_one, one_mul, Equiv.refl_symm, Equiv.refl_apply]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by fin_cases i <;> simp) with
    rfl | rfl | rfl | rfl | rfl
  · rw [polytope32Pt_zero, polytope32Pt_zero]
  · rw [polytope32Pt_one, polytope32Pt_one]
  · rw [polytope32Pt_two, polytope32Pt_two]
  · rw [polytope32Pt_three, polytope32Pt_three]
  · rw [polytope32Pt_four, polytope32Pt_four]
    simp [toricMonomial_eq_coe_unit, toricMonomialUnit_def, Fin.prod_univ_three,
      zpow_eq_of_q_sub_one_dvd hs (x 0), zpow_eq_of_q_sub_one_dvd ht (x 1)]

/-- Congruence modulo $q - 1$ or coordinate swap implies monomial equivalence of
$C_{P^{(3,2)}(s, t)}$ and $C_{P^{(3,2)}(s', t')}$ whenever $(s, t), (s', t') \ne (0, 0)$. -/
theorem isMonomialEquivalent_polytope32_of_mod_or_swap (F : Type*) [Field F] [Fintype F]
    {s t s' t' : ℤ}
    (hst : ¬ (s = 0 ∧ t = 0)) (hst' : ¬ (s' = 0 ∧ t' = 0))
    (h : (((Fintype.card F - 1 : ℕ) : ℤ) ∣ (s - s') ∧
            ((Fintype.card F - 1 : ℕ) : ℤ) ∣ (t - t')) ∨
          (((Fintype.card F - 1 : ℕ) : ℤ) ∣ (s - t') ∧
            ((Fintype.card F - 1 : ℕ) : ℤ) ∣ (t - s'))) :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices s t))
      (toricCode F (polytope32Vertices s' t')) := by
  rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact isMonomialEquivalent_polytope32_of_mod F hst hst' hs ht
  · exact (isMonomialEquivalent_polytope32_of_mod F hst (fun h0 ↦ hst' ⟨h0.2, h0.1⟩) hs ht).trans
      (isMonomialEquivalent_polytope32_swap_exact F t' s')

/-- Membership in the $12$-element $S_3 \times S_2$ congruence orbit modulo $q - 1$ implies
monomial equivalence of $C_{P^{(3,2)}(s, t)}$ and $C_{P^{(3,2)}(s', t')}$ whenever
$(s, t), (s', t') \ne (0, 0)$. -/
theorem isMonomialEquivalent_polytope32_of_s3s2Orbit (F : Type*) [Field F] [Fintype F]
    {s t s' t' : ℤ}
    (hst : ¬ (s = 0 ∧ t = 0)) (hst' : ¬ (s' = 0 ∧ t' = 0))
    (horb : Polytope32S3S2Orbit (Fintype.card F - 1) s t s' t') :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices s t))
      (toricCode F (polytope32Vertices s' t')) := by
  have mod_step : ∀ {u v : ℤ}, ¬ (u = 0 ∧ v = 0) →
      IsMonomialEquivalent (toricCode F (polytope32Vertices s t))
        (toricCode F (polytope32Vertices u v)) →
      ModPairCongr (Fintype.card F - 1) s' t' u v →
      IsMonomialEquivalent (toricCode F (polytope32Vertices s t))
        (toricCode F (polytope32Vertices s' t')) := by
    intro u v huv heq hmod
    have hm := ModPairCongr.symm hmod
    exact heq.trans (isMonomialEquivalent_polytope32_of_mod F huv hst' hm.1 hm.2)
  have h_swap := isMonomialEquivalent_polytope32_swap_exact F s t
  have h_ns := isMonomialEquivalent_polytope32_neg_sum_exact F s t
  have h_tns : IsMonomialEquivalent (toricCode F (polytope32Vertices s t))
      (toricCode F (polytope32Vertices (-s - t) s)) := by
    have h1 := h_swap.trans (isMonomialEquivalent_polytope32_neg_sum_exact F t s)
    rwa [show -t - s = -s - t by ring] at h1
  rcases horb with h | h | h | h | h | h | h | h | h | h | h | h
  · exact mod_step hst (IsMonomialEquivalent.refl _) h
  · exact mod_step (by omega) (isMonomialEquivalent_polytope32_neg_exact F s t) h
  · exact mod_step (by omega) h_swap h
  · exact mod_step (by omega) (h_swap.trans (isMonomialEquivalent_polytope32_neg_exact F t s)) h
  · exact mod_step (by omega)
      (h_tns.trans (isMonomialEquivalent_polytope32_swap_exact F (-s - t) s)) h
  · have he := (h_tns.trans (isMonomialEquivalent_polytope32_swap_exact F (-s - t) s)).trans
      (isMonomialEquivalent_polytope32_neg_exact F s (-s - t))
    rw [show -(-s - t) = s + t by ring] at he
    exact mod_step (by omega) he h
  · exact mod_step (by omega) h_tns h
  · have he := h_tns.trans (isMonomialEquivalent_polytope32_neg_exact F (-s - t) s)
    rw [show -(-s - t) = s + t by ring] at he
    exact mod_step (by omega) he h
  · exact mod_step (by omega)
      (h_ns.trans (isMonomialEquivalent_polytope32_swap_exact F (-s - t) t)) h
  · have he := (h_ns.trans (isMonomialEquivalent_polytope32_swap_exact F (-s - t) t)).trans
      (isMonomialEquivalent_polytope32_neg_exact F t (-s - t))
    rw [show -(-s - t) = s + t by ring] at he
    exact mod_step (by omega) he h
  · exact mod_step (by omega) h_ns h
  · have he := h_ns.trans (isMonomialEquivalent_polytope32_neg_exact F (-s - t) t)
    rw [show -(-s - t) = s + t by ring] at he
    exact mod_step (by omega) he h

/-- **Boundary torus-inversion equivalence**: along the modular anti-diagonal $(a, -a)$, whenever
$a \ne 0$, $a' \ne 0$, and $(q - 1) \mid (a a' + 1)$, the torus automorphism
$(x_0, x_1, x_2) \mapsto (x_0^{a'} x_1^{-a'} x_2, x_2, x_0)$ induces a monomial equivalence between
$C_{P^{(3,2)}(a, -a)}$ and $C_{P^{(3,2)}(a', -a')}$. -/
theorem isMonomialEquivalent_polytope32_antiDiag_inv (F : Type*) [Field F] [Fintype F]
    {a a' : ℤ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hdvd : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ (a * a' + 1)) :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices a (-a)))
      (toricCode F (polytope32Vertices a' (-a'))) := by
  classical
  have hst : ¬ (a = 0 ∧ -a = 0) := fun h ↦ ha h.1
  have hst' : ¬ (a' = 0 ∧ -a' = 0) := fun h ↦ ha' h.1
  have hdvd_neg : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ (a * (-a') - 1) := by
    rw [show a * (-a') - 1 = -(a * a' + 1) by ring]
    exact hdvd.neg_right
  have hdvd_neg' : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ ((-a') * a - 1) := by
    rw [mul_comm]; exact hdvd_neg
  have hzpow_aa' : ∀ w : Fˣ, (w ^ a) ^ (-a') = w := fun w ↦ by
    rw [← _root_.zpow_mul, zpow_eq_of_q_sub_one_dvd hdvd_neg w, zpow_one]
  have hzpow_a'a : ∀ w : Fˣ, (w ^ (-a')) ^ a = w := fun w ↦ by
    rw [← _root_.zpow_mul, zpow_eq_of_q_sub_one_dvd hdvd_neg' w, zpow_one]
  have hzpow_add1 : ∀ w : Fˣ, w ^ (a' * a + 1) = 1 := fun w ↦ by
    rw [zpow_eq_of_q_sub_one_dvd (b := 0) (by rw [sub_zero, mul_comm]; exact hdvd) w, zpow_zero]
  let e : (Fin 3 → Fˣ) ≃ (Fin 3 → Fˣ) :=
    { toFun := fun y ↦ ![y 2, (y 0 * (y 1)⁻¹ * y 2 ^ (-a')) ^ a, y 1]
      invFun := fun x ↦ ![x 0 ^ a' * x 1 ^ (-a') * x 2, x 2, x 0]
      left_inv := fun y ↦ by
        funext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          rw [hzpow_aa']
          calc
            (y 2) ^ a' * (y 0 * (y 1)⁻¹ * y 2 ^ (-a')) * y 1
                = y 0 * ((y 2) ^ a' * (y 2) ^ (-a')) * ((y 1)⁻¹ * y 1) := by ac_rfl
            _ = y 0 := by
                rw [← _root_.zpow_add, add_neg_cancel, zpow_zero, inv_mul_cancel, mul_one, mul_one]
        · rfl
        · rfl
      right_inv := fun x ↦ by
        funext i; fin_cases i
        · rfl
        · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          have hinner : (x 0 ^ a' * x 1 ^ (-a') * x 2) * (x 2)⁻¹ * (x 0) ^ (-a') =
              x 1 ^ (-a') := by
            calc
              (x 0 ^ a' * x 1 ^ (-a') * x 2) * (x 2)⁻¹ * (x 0) ^ (-a')
                  = x 1 ^ (-a') * (x 0 ^ a' * x 0 ^ (-a')) * (x 2 * (x 2)⁻¹) := by ac_rfl
              _ = x 1 ^ (-a') := by
                  rw [← _root_.zpow_add, add_neg_cancel, zpow_zero, mul_inv_cancel, mul_one,
                    mul_one]
          rw [hinner, hzpow_a'a]
        · rfl }
  let π : Fin 5 ≃ Fin 5 :=
    { toFun := ![0, 4, 3, 1, 2]
      invFun := ![0, 3, 4, 2, 1]
      left_inv := by decide
      right_inv := by decide }
  let σ : polytope32Vertices a (-a) ≃ polytope32Vertices a' (-a') :=
    (polytope32FinEquiv hst).symm.trans (π.trans (polytope32FinEquiv hst'))
  refine isMonomialEquivalent_toricCode_of_row_equiv (fun _ ↦ 1) e σ fun p x ↦ ?_
  obtain ⟨i, rfl⟩ := (polytope32FinEquiv hst).surjective p
  have hσ : (σ (polytope32FinEquiv hst i)).1 = polytope32Pt a' (-a') (π i) := by
    simp [σ]
  rw [hσ, polytope32FinEquiv_val, Units.val_one, one_mul, toricMonomial_eq_coe_unit,
    toricMonomial_eq_coe_unit]
  congr 1
  have he0 : e.symm x 0 = x 0 ^ a' * x 1 ^ (-a') * x 2 := rfl
  have he1 : e.symm x 1 = x 2 := rfl
  have he2 : e.symm x 2 = x 0 := rfl
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by fin_cases i <;> simp) with
    rfl | rfl | rfl | rfl | rfl
  · change toricMonomialUnit F ![0, 0, 0] (e.symm x) = toricMonomialUnit F ![0, 0, 0] x
    simp [toricMonomialUnit_def, Fin.prod_univ_three]
  · change toricMonomialUnit F ![1, 0, 0] (e.symm x) = toricMonomialUnit F ![a', -a', 1] x
    simp [toricMonomialUnit_def, Fin.prod_univ_three, he0]
  · change toricMonomialUnit F ![0, 1, 0] (e.symm x) = toricMonomialUnit F ![0, 0, 1] x
    simp [toricMonomialUnit_def, Fin.prod_univ_three, he1]
  · change toricMonomialUnit F ![0, 0, 1] (e.symm x) = toricMonomialUnit F ![1, 0, 0] x
    simp [toricMonomialUnit_def, Fin.prod_univ_three, he2]
  · change toricMonomialUnit F ![a, -a, 1] (e.symm x) = toricMonomialUnit F ![0, 1, 0] x
    simp only [toricMonomialUnit_def, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      he0, he1, he2, zpow_one, zpow_zero, one_mul, mul_one]
    rw [mul_zpow, mul_zpow, hzpow_a'a, ← _root_.zpow_mul (x 0)]
    calc
      (x 0 ^ (a' * a) * x 1 * x 2 ^ a) * x 2 ^ (-a) * x 0
          = x 1 * (x 0 ^ (a' * a) * x 0 ^ (1 : ℤ)) * (x 2 ^ a * x 2 ^ (-a)) := by
            rw [zpow_one]; ac_rfl
      _ = x 1 := by
            rw [← _root_.zpow_add, hzpow_add1, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
              mul_one, mul_one]

/-- Sufficiency direction of the sharp classification of $C_{P^{(3,2)}(s, t)}$: for $q \ge 4$ and
$(s, t), (s', t') \ne (0, 0)$, `Polytope32ModEquiv (q - 1) s t s' t'` implies monomial equivalence.
-/
theorem isMonomialEquivalent_polytope32_of_modEquiv (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s t s' t' : ℤ}
    (hst : ¬ (s = 0 ∧ t = 0)) (hst' : ¬ (s' = 0 ∧ t' = 0))
    (h : Polytope32ModEquiv (Fintype.card F - 1) s t s' t') :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices s t))
      (toricCode F (polytope32Vertices s' t')) := by
  rcases h with horb | ⟨a, a', horb1, horb2, hdvd⟩
  · exact isMonomialEquivalent_polytope32_of_s3s2Orbit F hst hst' horb
  · have hm_ge3 : (3 : ℤ) ≤ ((Fintype.card F - 1 : ℕ) : ℤ) := by omega
    have h1_not_dvd : ¬ (((Fintype.card F - 1 : ℕ) : ℤ) ∣ 1) := by
      rintro ⟨k, hk⟩
      have hk_gt : (0 : ℤ) < k := by nlinarith
      nlinarith
    have ha : a ≠ 0 := fun ha0 ↦ h1_not_dvd (by simpa [ha0] using hdvd)
    have ha' : a' ≠ 0 := fun ha0 ↦ h1_not_dvd (by simpa [ha0] using hdvd)
    have he1 := isMonomialEquivalent_polytope32_of_s3s2Orbit F hst (fun h0 ↦ ha h0.1) horb1
    have he2 := isMonomialEquivalent_polytope32_antiDiag_inv F ha ha' hdvd
    have he3 := isMonomialEquivalent_polytope32_of_s3s2Orbit F hst' (fun h0 ↦ ha' h0.1) horb2
    exact (he1.trans he2).trans he3.symm

end Sufficiency

/-! ### 3. Necessity proof and sharp `iff` classification (`prop:523` repaired) -/

section NecessityAndIff

private lemma s3s2Orbit_of_perm_top_fixed {m : ℕ} {s t s' t' lam : ℤ}
    (π : Fin 5 ≃ Fin 5)
    (hw : ∀ k : Fin 5,
      (m : ℤ) ∣ ((![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k -
        lam * (![-(s + t), s, t, 1, -1] : Fin 5 → ℤ) (π k)))
    (h34 : (π 3 = 3 ∧ π 4 = 4) ∨ (π 3 = 4 ∧ π 4 = 3)) :
    Polytope32S3S2Orbit m s t s' t' := by
  have h1_ne : π 1 ≠ π 2 := fun h ↦ absurd (π.injective h) (by decide)
  have h1_not34 : π 1 ≠ π 3 ∧ π 1 ≠ π 4 :=
    ⟨fun h ↦ absurd (π.injective h) (by decide), fun h ↦ absurd (π.injective h) (by decide)⟩
  have h2_not34 : π 2 ≠ π 3 ∧ π 2 ≠ π 4 :=
    ⟨fun h ↦ absurd (π.injective h) (by decide), fun h ↦ absurd (π.injective h) (by decide)⟩
  let w : Fin 5 → ℤ := ![-(s + t), s, t, 1, -1]
  have hs' : (m : ℤ) ∣ (s' - lam * w (π 1)) := hw 1
  have ht' : (m : ℤ) ∣ (t' - lam * w (π 2)) := hw 2
  rcases h34 with ⟨hπ3, hπ4⟩ | ⟨hπ3, hπ4⟩
  · have hlam1 : (m : ℤ) ∣ (1 - lam) := by simpa [hπ3] using hw 3
    have hs'_1 : (m : ℤ) ∣ (s' - w (π 1)) := by
      rw [show s' - w (π 1) = (s' - lam * w (π 1)) + w (π 1) * (lam - 1) by ring]
      exact dvd_add hs' (dvd_mul_of_dvd_right (by simpa [neg_sub] using hlam1.neg_right) _)
    have ht'_1 : (m : ℤ) ∣ (t' - w (π 2)) := by
      rw [show t' - w (π 2) = (t' - lam * w (π 2)) + w (π 2) * (lam - 1) by ring]
      exact dvd_add ht' (dvd_mul_of_dvd_right (by simpa [neg_sub] using hlam1.neg_right) _)
    have h1_lt3 : π 1 = 0 ∨ π 1 = 1 ∨ π 1 = 2 := by
      have := h1_not34; rw [hπ3, hπ4] at this
      generalize π 1 = i at this; fin_cases i <;> simp_all
    have h2_lt3 : π 2 = 0 ∨ π 2 = 1 ∨ π 2 = 2 := by
      have := h2_not34; rw [hπ3, hπ4] at this
      generalize π 2 = i at this; fin_cases i <;> simp_all
    rcases h1_lt3 with hi1 | hi1 | hi1 <;> rcases h2_lt3 with hi2 | hi2 | hi2
    · exact absurd (hi1.trans hi2.symm) h1_ne
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simpa [w, sub_eq_add_neg, add_comm, add_left_comm] using hs'_1,
         by simpa [w] using ht'_1⟩))))))
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simpa [w, sub_eq_add_neg, add_comm, add_left_comm] using hs'_1,
         by simpa [w] using ht'_1⟩))))))))))
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simpa [w] using hs'_1,
         by simpa [w, sub_eq_add_neg, add_comm, add_left_comm] using ht'_1⟩))))
    · exact absurd (hi1.trans hi2.symm) h1_ne
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inl ⟨by simpa [w] using hs'_1, by simpa [w] using ht'_1⟩
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simpa [w] using hs'_1,
         by simpa [w, sub_eq_add_neg, add_comm, add_left_comm] using ht'_1⟩))))))))
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inr (Or.inl ⟨by simpa [w] using hs'_1, by simpa [w] using ht'_1⟩))
    · exact absurd (hi1.trans hi2.symm) h1_ne
  · have hlam_neg1 : (m : ℤ) ∣ (1 + lam) := by
      have h := hw 3; rw [hπ3] at h; simpa [sub_eq_add_neg] using h
    have hs'_1 : (m : ℤ) ∣ (s' - (-w (π 1))) := by
      rw [show s' - (-w (π 1)) = (s' - lam * w (π 1)) + w (π 1) * (1 + lam) by ring]
      exact dvd_add hs' (dvd_mul_of_dvd_right hlam_neg1 _)
    have ht'_1 : (m : ℤ) ∣ (t' - (-w (π 2))) := by
      rw [show t' - (-w (π 2)) = (t' - lam * w (π 2)) + w (π 2) * (1 + lam) by ring]
      exact dvd_add ht' (dvd_mul_of_dvd_right hlam_neg1 _)
    have h1_lt3 : π 1 = 0 ∨ π 1 = 1 ∨ π 1 = 2 := by
      have := h1_not34; rw [hπ3, hπ4] at this
      generalize π 1 = i at this; fin_cases i <;> simp_all
    have h2_lt3 : π 2 = 0 ∨ π 2 = 1 ∨ π 2 = 2 := by
      have := h2_not34; rw [hπ3, hπ4] at this
      generalize π 2 = i at this; fin_cases i <;> simp_all
    rcases h1_lt3 with hi1 | hi1 | hi1 <;> rcases h2_lt3 with hi2 | hi2 | hi2
    · exact absurd (hi1.trans hi2.symm) h1_ne
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simpa [w] using hs'_1, by simpa [w] using ht'_1⟩)))))))
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨by simpa [w] using hs'_1, by simpa [w] using ht'_1⟩))))))))))
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simpa [w] using hs'_1, by simpa [w] using ht'_1⟩)))))
    · exact absurd (hi1.trans hi2.symm) h1_ne
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inl ⟨by simpa [w] using hs'_1, by simpa [w] using ht'_1⟩)
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simpa [w] using hs'_1, by simpa [w] using ht'_1⟩)))))))))
    · rw [hi1] at hs'_1; rw [hi2] at ht'_1
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa [w] using hs'_1, by simpa [w] using ht'_1⟩)))
    · exact absurd (hi1.trans hi2.symm) h1_ne

private lemma s3s2Orbit_antiDiag_of_zero_idx {m : ℕ} {s t : ℤ} (i₀ j₁ : Fin 5)
    (hi₀ : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2) (hj₁ : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2) (hne : i₀ ≠ j₁)
    (hw0 : (m : ℤ) ∣ (![-(s + t), s, t, 1, -1] : Fin 5 → ℤ) i₀) :
    let a := (![-(s + t), s, t, 1, -1] : Fin 5 → ℤ) j₁
    Polytope32S3S2Orbit m s t a (-a) := by
  intro a
  rcases hi₀ with rfl | rfl | rfl <;> rcases hj₁ with rfl | rfl | rfl
  · exact absurd rfl hne
  · refine Or.inl ⟨by simp [a], ?_⟩
    simp only [a, Matrix.cons_val_one]
    simp only [Matrix.cons_val_zero] at hw0
    simpa [show -s - t = -(s + t) by ring] using hw0
  · refine Or.inr (Or.inr (Or.inl ⟨by simp [a], ?_⟩))
    simp only [a, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp only [Matrix.cons_val_zero] at hw0
    simpa [show -t - s = -(s + t) by ring] using hw0
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))))))))
    · change (m : ℤ) ∣ (-(s + t) - (-s - t))
      rw [show -(s + t) - (-s - t) = 0 by ring]; exact dvd_zero _
    · change (m : ℤ) ∣ (-(-(s + t)) - t)
      change (m : ℤ) ∣ s at hw0
      rw [show -(-(s + t)) - t = s by ring]; exact hw0
  · exact absurd rfl hne
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))))))
    · simp [a]
    · change (m : ℤ) ∣ (-t - (-s - t))
      change (m : ℤ) ∣ s at hw0
      rw [show -t - (-s - t) = s by ring]; exact hw0
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))))
    · change (m : ℤ) ∣ (-(s + t) - (-s - t))
      rw [show -(s + t) - (-s - t) = 0 by ring]; exact dvd_zero _
    · change (m : ℤ) ∣ (-(-(s + t)) - s)
      change (m : ℤ) ∣ t at hw0
      rw [show -(-(s + t)) - s = t by ring]; exact hw0
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [a], ?_⟩))))
    change (m : ℤ) ∣ (-s - (-s - t))
    change (m : ℤ) ∣ t at hw0
    rw [show -s - (-s - t) = t by ring]; exact hw0
  · exact absurd rfl hne

private lemma modEquiv_of_perm_weights {m : ℕ} {s t s' t' lam : ℤ}
    (π : Fin 5 ≃ Fin 5)
    (hw : ∀ k : Fin 5,
      (m : ℤ) ∣ ((![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k -
        lam * (![-(s + t), s, t, 1, -1] : Fin 5 → ℤ) (π k))) :
    Polytope32ModEquiv m s t s' t' := by
  classical
  let w : Fin 5 → ℤ := ![-(s + t), s, t, 1, -1]
  have h3 : (m : ℤ) ∣ (1 - lam * w (π 3)) := hw 3
  have h4 : (m : ℤ) ∣ (-1 - lam * w (π 4)) := hw 4
  have hsum_lam : (m : ℤ) ∣ (lam * (w (π 3) + w (π 4))) := by
    rw [show lam * (w (π 3) + w (π 4)) = -((1 - lam * w (π 3)) + (-1 - lam * w (π 4))) by ring]
    exact (dvd_add h3 h4).neg_right
  have hsum34 : (m : ℤ) ∣ (w (π 3) + w (π 4)) := by
    rw [show w (π 3) + w (π 4) =
      (w (π 3) + w (π 4)) * (1 - lam * w (π 3)) + w (π 3) * (lam * (w (π 3) + w (π 4))) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_right hsum_lam _)
  have h3_ne_4 : π 3 ≠ π 4 := fun h ↦ absurd (π.injective h) (by decide)
  by_cases h3_in : π 3 = 3 ∨ π 3 = 4
  · by_cases h4_in : π 4 = 3 ∨ π 4 = 4
    · refine Or.inl (s3s2Orbit_of_perm_top_fixed π hw ?_)
      rcases h3_in with h3v | h3v <;> rcases h4_in with h4v | h4v
      · exact absurd (h3v.trans h4v.symm) h3_ne_4
      · exact Or.inl ⟨h3v, h4v⟩
      · exact Or.inr ⟨h3v, h4v⟩
      · exact absurd (h3v.trans h4v.symm) h3_ne_4
    · let b' : Fin 5 := if π 3 = 3 then 4 else 3
      have hb'_ne_3 : b' ≠ π 3 := by rcases h3_in with h3v | h3v <;> simp [b', h3v]
      have hwb' : w b' = -w (π 3) := by rcases h3_in with h3v | h3v <;> simp [b', w, h3v]
      have hw_swap_eq : (m : ℤ) ∣ (w (π 4) - w b') := by
        rw [hwb', sub_neg_eq_add, add_comm]; exact hsum34
      let τ : Fin 5 ≃ Fin 5 := Equiv.swap (π 4) b'
      let π' : Fin 5 ≃ Fin 5 := π.trans τ
      have hw' : ∀ k : Fin 5,
          (m : ℤ) ∣ ((![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k - lam * w (π' k)) := by
        intro k
        have hdiff : (m : ℤ) ∣ (w (π k) - w (π' k)) := by
          dsimp only [π', Equiv.trans_apply, τ]
          by_cases hk1 : π k = π 4
          · rw [hk1, Equiv.swap_apply_left]; exact hw_swap_eq
          · by_cases hk2 : π k = b'
            · rw [hk2, Equiv.swap_apply_right]
              simpa [neg_sub] using hw_swap_eq.neg_right
            · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2, sub_self]; exact dvd_zero _
        rw [show (![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k - lam * w (π' k) =
          ((![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k - lam * w (π k)) +
            lam * (w (π k) - w (π' k)) by ring]
        exact dvd_add (hw k) (dvd_mul_of_dvd_right hdiff _)
      refine Or.inl (s3s2Orbit_of_perm_top_fixed π' hw' ?_)
      have hπ'3 : π' 3 = π 3 := by
        dsimp only [π', Equiv.trans_apply, τ]
        exact Equiv.swap_apply_of_ne_of_ne h3_ne_4 hb'_ne_3.symm
      have hπ'4 : π' 4 = b' := by simp [π', τ]
      rw [hπ'3, hπ'4]
      rcases h3_in with h3v | h3v <;> simp [b', h3v]
  · by_cases h4_in : π 4 = 3 ∨ π 4 = 4
    · let b' : Fin 5 := if π 4 = 3 then 4 else 3
      have hb'_ne_4 : b' ≠ π 4 := by rcases h4_in with h4v | h4v <;> simp [b', h4v]
      have hwb' : w b' = -w (π 4) := by rcases h4_in with h4v | h4v <;> simp [b', w, h4v]
      have hw_swap_eq : (m : ℤ) ∣ (w (π 3) - w b') := by
        rw [hwb', sub_neg_eq_add]; exact hsum34
      let τ : Fin 5 ≃ Fin 5 := Equiv.swap (π 3) b'
      let π' : Fin 5 ≃ Fin 5 := π.trans τ
      have hw' : ∀ k : Fin 5,
          (m : ℤ) ∣ ((![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k - lam * w (π' k)) := by
        intro k
        have hdiff : (m : ℤ) ∣ (w (π k) - w (π' k)) := by
          dsimp only [π', Equiv.trans_apply, τ]
          by_cases hk1 : π k = π 3
          · rw [hk1, Equiv.swap_apply_left]; exact hw_swap_eq
          · by_cases hk2 : π k = b'
            · rw [hk2, Equiv.swap_apply_right]
              simpa [neg_sub] using hw_swap_eq.neg_right
            · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2, sub_self]; exact dvd_zero _
        rw [show (![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k - lam * w (π' k) =
          ((![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k - lam * w (π k)) +
            lam * (w (π k) - w (π' k)) by ring]
        exact dvd_add (hw k) (dvd_mul_of_dvd_right hdiff _)
      refine Or.inl (s3s2Orbit_of_perm_top_fixed π' hw' ?_)
      have hπ'3 : π' 3 = b' := by simp [π', τ]
      have hπ'4 : π' 4 = π 4 := by
        dsimp only [π', Equiv.trans_apply, τ]
        exact Equiv.swap_apply_of_ne_of_ne h3_ne_4.symm hb'_ne_4.symm
      rw [hπ'3, hπ'4]
      rcases h4_in with h4v | h4v <;> simp [b', h4v]
    · right
      have h3_lt3 : π 3 = 0 ∨ π 3 = 1 ∨ π 3 = 2 := by
        generalize π 3 = i at h3_in; fin_cases i <;> simp_all
      have h4_lt3 : π 4 = 0 ∨ π 4 = 1 ∨ π 4 = 2 := by
        generalize π 4 = i at h4_in; fin_cases i <;> simp_all
      have hex_i₀ : ∃ i₀ : Fin 5,
          (i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2) ∧ i₀ ≠ π 3 ∧ i₀ ≠ π 4 ∧
            w i₀ + (w (π 3) + w (π 4)) = 0 := by
        rcases h3_lt3 with h3v | h3v | h3v <;> rcases h4_lt3 with h4v | h4v | h4v
        · exact absurd (h3v.trans h4v.symm) h3_ne_4
        · refine ⟨2, Or.inr (Or.inr rfl), by rw [h3v]; decide, by rw [h4v]; decide, ?_⟩
          rw [h3v, h4v]; change t + (-(s + t) + s) = 0; ring
        · refine ⟨1, Or.inr (Or.inl rfl), by rw [h3v]; decide, by rw [h4v]; decide, ?_⟩
          rw [h3v, h4v]; change s + (-(s + t) + t) = 0; ring
        · refine ⟨2, Or.inr (Or.inr rfl), by rw [h3v]; decide, by rw [h4v]; decide, ?_⟩
          rw [h3v, h4v]; change t + (s + -(s + t)) = 0; ring
        · exact absurd (h3v.trans h4v.symm) h3_ne_4
        · refine ⟨0, Or.inl rfl, by rw [h3v]; decide, by rw [h4v]; decide, ?_⟩
          rw [h3v, h4v]; change -(s + t) + (s + t) = 0; ring
        · refine ⟨1, Or.inr (Or.inl rfl), by rw [h3v]; decide, by rw [h4v]; decide, ?_⟩
          rw [h3v, h4v]; change s + (t + -(s + t)) = 0; ring
        · refine ⟨0, Or.inl rfl, by rw [h3v]; decide, by rw [h4v]; decide, ?_⟩
          rw [h3v, h4v]; change -(s + t) + (t + s) = 0; ring
        · exact absurd (h3v.trans h4v.symm) h3_ne_4
      obtain ⟨i₀, hi₀_lt, hi₀_ne3, hi₀_ne4, hi₀_sum⟩ := hex_i₀
      have hwi₀ : (m : ℤ) ∣ w i₀ := by
        rw [show w i₀ = -(w (π 3) + w (π 4)) by linarith [hi₀_sum]]
        exact hsum34.neg_right
      refine ⟨w (π 3), -lam,
        s3s2Orbit_antiDiag_of_zero_idx i₀ (π 3) hi₀_lt h3_lt3 hi₀_ne3 hwi₀, ?_, ?_⟩
      · let k₀ : Fin 5 := π.symm i₀
        have hk₀_ne3 : k₀ ≠ 3 := fun h ↦
          hi₀_ne3 (by rw [← π.apply_symm_apply i₀]; exact congrArg π h)
        have hk₀_ne4 : k₀ ≠ 4 := fun h ↦
          hi₀_ne4 (by rw [← π.apply_symm_apply i₀]; exact congrArg π h)
        have hk₀_lt3 : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 := by
          generalize hkv : k₀ = kv at hk₀_ne3 hk₀_ne4
          fin_cases kv <;> simp_all
        have hwk₀ : (m : ℤ) ∣ (![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k₀ := by
          have hk := hw k₀
          have hπk₀ : π k₀ = i₀ := π.apply_symm_apply i₀
          rw [hπk₀] at hk
          rw [show (![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k₀ =
            ((![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) k₀ - lam * w i₀) + lam * w i₀ by ring]
          exact dvd_add hk (dvd_mul_of_dvd_right hwi₀ _)
        let j₁' : Fin 5 := π.symm 4
        have hj₁'_lt3 : j₁' = 0 ∨ j₁' = 1 ∨ j₁' = 2 := by
          have hj3 : j₁' ≠ 3 := fun h ↦ h3_in (Or.inr (by
            have := congrArg π h; simpa [j₁'] using this.symm))
          have hj4 : j₁' ≠ 4 := fun h ↦ h4_in (Or.inr (by
            have := congrArg π h; simpa [j₁'] using this.symm))
          generalize hjv : j₁' = jv at hj3 hj4
          fin_cases jv <;> simp_all
        have hk₀_ne_j₁' : k₀ ≠ j₁' := fun h ↦ by
          have := congrArg π h
          simp only [k₀, j₁', Equiv.apply_symm_apply] at this
          rcases hi₀_lt with h0 | h0 | h0 <;> rw [h0] at this <;> exact absurd this (by decide)
        have horb_raw :=
          s3s2Orbit_antiDiag_of_zero_idx k₀ j₁' hk₀_lt3 hj₁'_lt3 hk₀_ne_j₁' hwk₀
        have hwj₁' : (m : ℤ) ∣ ((![-(s' + t'), s', t', 1, -1] : Fin 5 → ℤ) j₁' - (-lam)) := by
          have hj := hw j₁'
          have hπj : π j₁' = 4 := π.apply_symm_apply 4
          rw [hπj] at hj
          simpa [w, mul_neg] using hj
        have htrans_anti : ∀ {u v c d : ℤ}, Polytope32S3S2Orbit m u v c (-c) →
            (m : ℤ) ∣ (c - d) → Polytope32S3S2Orbit m u v d (-d) := by
          intro u v c d horb hcd
          have hmc : ModPairCongr m d (-d) c (-c) :=
            ⟨by simpa [neg_sub] using hcd.neg_right,
             by simpa [show -d - -c = c - d by ring] using hcd⟩
          rcases horb with h | h | h | h | h | h | h | h | h | h | h | h
          · exact Or.inl (hmc.trans h)
          · exact Or.inr (Or.inl (hmc.trans h))
          · exact Or.inr (Or.inr (Or.inl (hmc.trans h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hmc.trans h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmc.trans h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmc.trans h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmc.trans h)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (hmc.trans h))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (hmc.trans h)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (hmc.trans h))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl (hmc.trans h)))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (hmc.trans h)))))))))))
        simpa using htrans_anti horb_raw hwj₁'
      · rw [show w (π 3) * (-lam) + 1 = 1 - lam * w (π 3) by ring]
        exact h3

/-- **Sharp Repaired Proposition 4.2.3 (`manuscript.tex`, lines 696–712)**: over any finite field
$F$ of cardinality $q \ge 4$, for $t \ne 0$, $t' \ne 0$, and $\gcd(s, t) = \gcd(s', t') = 1$, the
$5$-dimensional toric codes $C_{P^{(3,2)}(s, t)}$ and $C_{P^{(3,2)}(s', t')}$ are monomially
equivalent if and only if `Polytope32ModEquiv (q - 1) s t s' t'` holds. -/
theorem isMonomialEquivalent_polytope32_iff (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s t s' t' : ℤ}
    (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hgcd : Nat.gcd s.natAbs t.natAbs = 1) (hgcd' : Nat.gcd s'.natAbs t'.natAbs = 1) :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices s t))
      (toricCode F (polytope32Vertices s' t')) ↔
    Polytope32ModEquiv (Fintype.card F - 1) s t s' t' := by
  classical
  have hst : ¬ (s = 0 ∧ t = 0) := fun h ↦ ht h.2
  have hst' : ¬ (s' = 0 ∧ t' = 0) := fun h ↦ ht' h.2
  constructor
  · intro heq
    obtain ⟨σ, hσ_inj, hσ_rel⟩ := exists_polytope32_character_relation hq ht hgcd heq.symm
    let eS' := polytope32FinEquiv hst'
    let eS := polytope32FinEquiv hst
    let m : ℕ := Fintype.card F - 1
    have hm_ge3 : (3 : ℤ) ≤ (m : ℤ) := by omega
    have hnot_dvd_one : ¬ ((m : ℤ) ∣ 1) := by
      rintro ⟨k, hk⟩
      have : (0 : ℤ) < k := by nlinarith
      nlinarith
    have hnot_dvd_neg_one : ¬ ((m : ℤ) ∣ -1) := fun h ↦ hnot_dvd_one (by simpa using h.neg_right)
    have hnot_both_s't' : ¬ ((m : ℤ) ∣ s' ∧ (m : ℤ) ∣ t') := by
      rintro ⟨hms, hmt⟩
      have h1 : m ∣ s'.natAbs := Int.natCast_dvd.mp hms
      have h2 : m ∣ t'.natAbs := Int.natCast_dvd.mp hmt
      have hd := Nat.dvd_gcd h1 h2
      rw [hgcd'] at hd
      have : m ≤ 1 := Nat.le_of_dvd (by decide) hd
      omega
    have hπ_inj : Function.Injective (fun k : Fin 5 ↦ eS.symm (σ (eS' k))) := by
      intro k₁ k₂ hk
      by_contra hne
      have hσ_eq : σ (eS' k₁) = σ (eS' k₂) := eS.symm.injective hk
      apply hσ_inj (eS' k₁) (eS' k₂) _ hσ_eq
      rcases (show k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 ∨ k₁ = 3 ∨ k₁ = 4 by fin_cases k₁ <;> simp) with
          rfl | rfl | rfl | rfl | rfl <;>
        rcases (show k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2 ∨ k₂ = 3 ∨ k₂ = 4 by fin_cases k₂ <;> simp) with
          rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hne
        | (refine ⟨0, ?_⟩; change ¬ ((m : ℤ) ∣ (0 - 1)); simpa using hnot_dvd_neg_one)
        | (refine ⟨0, ?_⟩; change ¬ ((m : ℤ) ∣ (1 - 0)); simpa using hnot_dvd_one)
        | (refine ⟨1, ?_⟩; change ¬ ((m : ℤ) ∣ (0 - 1)); simpa using hnot_dvd_neg_one)
        | (refine ⟨1, ?_⟩; change ¬ ((m : ℤ) ∣ (1 - 0)); simpa using hnot_dvd_one)
        | (refine ⟨2, ?_⟩; change ¬ ((m : ℤ) ∣ (0 - 1)); simpa using hnot_dvd_neg_one)
        | (refine ⟨2, ?_⟩; change ¬ ((m : ℤ) ∣ (1 - 0)); simpa using hnot_dvd_one)
        | (by_cases hms : (m : ℤ) ∣ s'
           · refine ⟨1, ?_⟩
             have hmt : ¬ ((m : ℤ) ∣ t') := fun hmt ↦ hnot_both_s't' ⟨hms, hmt⟩
             first
               | (change ¬ ((m : ℤ) ∣ (0 - t')); intro hd; exact hmt (by simpa using hd.neg_right))
               | (change ¬ ((m : ℤ) ∣ (t' - 0)); intro hd; exact hmt (by simpa using hd))
           · refine ⟨0, ?_⟩
             first
               | (change ¬ ((m : ℤ) ∣ (0 - s')); intro hd; exact hms (by simpa using hd.neg_right))
               | (change ¬ ((m : ℤ) ∣ (s' - 0)); intro hd; exact hms (by simpa using hd)))
    let π_inv : Fin 5 ≃ Fin 5 :=
      (Equiv.ofBijective (fun k : Fin 5 ↦ eS.symm (σ (eS' k)))
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hπ_inj, rfl⟩)).symm
    have hσ_val : ∀ k : Fin 5, (σ (eS' k)).1 = polytope32Pt s t (π_inv.symm k) := by
      intro k
      have hk : eS.symm (σ (eS' k)) = π_inv.symm k := rfl
      have h1 : σ (eS' k) = eS (π_inv.symm k) := by rw [← hk, Equiv.apply_symm_apply]
      rw [h1, polytope32FinEquiv_val]
    let w' : Fin 5 → ℤ := ![-(s' + t'), s', t', 1, -1]
    let wS' : polytope32Vertices s' t' → ℤ := fun p ↦ w' (eS'.symm p)
    have hw0 : ∑ p : polytope32Vertices s' t', wS' p = 0 := by
      rw [← Equiv.sum_comp eS']
      simp only [wS', Equiv.symm_apply_apply, Fin.sum_univ_five]
      change -(s' + t') + s' + t' + 1 + -1 = 0
      ring
    have hw_lin : ∀ i : Fin 3, ∑ p : polytope32Vertices s' t', wS' p * p.1 i = 0 := by
      intro i
      rw [← Equiv.sum_comp eS']
      simp only [wS', Equiv.symm_apply_apply]
      change ∑ k : Fin 5, w' k * polytope32Pt s' t' k i = 0
      rw [Fin.sum_univ_five]
      fin_cases i
      · change -(s' + t') * 0 + s' * 1 + t' * 0 + 1 * 0 + -1 * s' = 0; ring
      · change -(s' + t') * 0 + s' * 0 + t' * 1 + 1 * 0 + -1 * t' = 0; ring
      · change -(s' + t') * 0 + s' * 0 + t' * 0 + 1 * 1 + -1 * 1 = 0; ring
    have hrel_i : ∀ i : Fin 3, (m : ℤ) ∣ ∑ j : Fin 5, w' (π_inv j) * polytope32Pt s t j i := by
      intro i
      have h := hσ_rel wS' hw0 hw_lin i
      rw [← Equiv.sum_comp eS'] at h
      simp only [wS', Equiv.symm_apply_apply, hσ_val] at h
      rw [← Equiv.sum_comp π_inv] at h
      simpa only [Equiv.symm_apply_apply] using h
    have hsum_v :
        w' (π_inv 0) + w' (π_inv 1) + w' (π_inv 2) + w' (π_inv 3) + w' (π_inv 4) = 0 := by
      have h : ∑ j : Fin 5, w' (π_inv j) = 0 := by
        rw [Equiv.sum_comp π_inv, Fin.sum_univ_five]
        change -(s' + t') + s' + t' + 1 + -1 = 0
        ring
      rwa [Fin.sum_univ_five] at h
    have hr0 : (m : ℤ) ∣ (w' (π_inv 1) + w' (π_inv 4) * s) := by
      have h := hrel_i 0
      rw [Fin.sum_univ_five] at h
      change (m : ℤ) ∣ (w' (π_inv 0) * 0 + w' (π_inv 1) * 1 + w' (π_inv 2) * 0 +
        w' (π_inv 3) * 0 + w' (π_inv 4) * s) at h
      convert h using 1; ring
    have hr1 : (m : ℤ) ∣ (w' (π_inv 2) + w' (π_inv 4) * t) := by
      have h := hrel_i 1
      rw [Fin.sum_univ_five] at h
      change (m : ℤ) ∣ (w' (π_inv 0) * 0 + w' (π_inv 1) * 0 + w' (π_inv 2) * 1 +
        w' (π_inv 3) * 0 + w' (π_inv 4) * t) at h
      convert h using 1; ring
    have hr2 : (m : ℤ) ∣ (w' (π_inv 3) + w' (π_inv 4)) := by
      have h := hrel_i 2
      rw [Fin.sum_univ_five] at h
      change (m : ℤ) ∣ (w' (π_inv 0) * 0 + w' (π_inv 1) * 0 + w' (π_inv 2) * 0 +
        w' (π_inv 3) * 1 + w' (π_inv 4) * 1) at h
      convert h using 1; ring
    let lam : ℤ := -w' (π_inv 4)
    have hv_congr : ∀ j : Fin 5,
        (m : ℤ) ∣ (w' (π_inv j) - lam * (![-(s + t), s, t, 1, -1] : Fin 5 → ℤ) j) := by
      intro j
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by fin_cases j <;> simp) with
        rfl | rfl | rfl | rfl | rfl
      · change (m : ℤ) ∣ (w' (π_inv 0) - -w' (π_inv 4) * -(s + t))
        rw [show w' (π_inv 0) - -w' (π_inv 4) * -(s + t) =
          -(w' (π_inv 1) + w' (π_inv 4) * s) - (w' (π_inv 2) + w' (π_inv 4) * t) -
            (w' (π_inv 3) + w' (π_inv 4)) by linarith [hsum_v]]
        exact dvd_sub (dvd_sub hr0.neg_right hr1) hr2
      · change (m : ℤ) ∣ (w' (π_inv 1) - -w' (π_inv 4) * s)
        rw [show w' (π_inv 1) - -w' (π_inv 4) * s = w' (π_inv 1) + w' (π_inv 4) * s by ring]
        exact hr0
      · change (m : ℤ) ∣ (w' (π_inv 2) - -w' (π_inv 4) * t)
        rw [show w' (π_inv 2) - -w' (π_inv 4) * t = w' (π_inv 2) + w' (π_inv 4) * t by ring]
        exact hr1
      · change (m : ℤ) ∣ (w' (π_inv 3) - -w' (π_inv 4) * 1)
        rw [show w' (π_inv 3) - -w' (π_inv 4) * 1 = w' (π_inv 3) + w' (π_inv 4) by ring]
        exact hr2
      · change (m : ℤ) ∣ (w' (π_inv 4) - -w' (π_inv 4) * -1)
        simp
    refine modEquiv_of_perm_weights (lam := lam) π_inv.symm fun k ↦ ?_
    have hk := hv_congr (π_inv.symm k)
    rw [Equiv.apply_symm_apply] at hk
    exact hk
  · exact isMonomialEquivalent_polytope32_of_modEquiv F hq hst hst'

/-- Off the three modular boundary lines $s \equiv 0$, $t \equiv 0$, and $s + t \equiv 0
\pmod{q - 1}$ (in particular whenever $0 < s \le t$ and $s + t < q - 1$), `Polytope32ModEquiv`
collapses to the $12$-element $S_3 \times S_2$ unimodular symmetry orbit `Polytope32S3S2Orbit`. -/
theorem isMonomialEquivalent_polytope32_iff_s3s2Orbit (F : Type*) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s t s' t' : ℤ}
    (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hgcd : Nat.gcd s.natAbs t.natAbs = 1) (hgcd' : Nat.gcd s'.natAbs t'.natAbs = 1)
    (hs_nb : ¬ (((Fintype.card F - 1 : ℕ) : ℤ) ∣ s))
    (ht_nb : ¬ (((Fintype.card F - 1 : ℕ) : ℤ) ∣ t))
    (hst_nb : ¬ (((Fintype.card F - 1 : ℕ) : ℤ) ∣ (s + t))) :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices s t))
      (toricCode F (polytope32Vertices s' t')) ↔
    Polytope32S3S2Orbit (Fintype.card F - 1) s t s' t' := by
  rw [isMonomialEquivalent_polytope32_iff F hq ht ht' hgcd hgcd']
  refine ⟨?_, Or.inl⟩
  rintro (horb | ⟨a, a', horb1, _, _⟩)
  · exact horb
  · exfalso
    rcases horb1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hst_nb (by
        rw [show s + t = -((a - s) + (-a - t)) by ring]; exact (dvd_add h1 h2).neg_right)
    · exact hst_nb (by rw [show s + t = (a - -s) + (-a - -t) by ring]; exact dvd_add h1 h2)
    · exact hst_nb (by
        rw [show s + t = -((a - t) + (-a - s)) by ring]; exact (dvd_add h1 h2).neg_right)
    · exact hst_nb (by rw [show s + t = (a - -t) + (-a - -s) by ring]; exact dvd_add h1 h2)
    · exact ht_nb (by rw [show t = (a - s) + (-a - (-s - t)) by ring]; exact dvd_add h1 h2)
    · exact ht_nb (by
        rw [show t = -((a - -s) + (-a - (s + t))) by ring]; exact (dvd_add h1 h2).neg_right)
    · exact ht_nb (by rw [show t = (a - (-s - t)) + (-a - s) by ring]; exact dvd_add h1 h2)
    · exact ht_nb (by
        rw [show t = -((a - (s + t)) + (-a - -s)) by ring]; exact (dvd_add h1 h2).neg_right)
    · exact hs_nb (by rw [show s = (a - t) + (-a - (-s - t)) by ring]; exact dvd_add h1 h2)
    · exact hs_nb (by
        rw [show s = -((a - -t) + (-a - (s + t))) by ring]; exact (dvd_add h1 h2).neg_right)
    · exact hs_nb (by rw [show s = (a - (-s - t)) + (-a - t) by ring]; exact dvd_add h1 h2)
    · exact hs_nb (by
        rw [show s = -((a - (s + t)) + (-a - -t)) by ring]; exact (dvd_add h1 h2).neg_right)

/-! ### 4. Counterexamples to Proposition 4.2.3 (`manuscript.tex`, lines 696–712) -/

/-- **Erratum 3 counterexample (modulo $q - 1$ shift, $\mathbb{F}_{13}$)**: over $\mathbb{F}_{13}$,
the preprint's claim that $C_{P^{(3,2)}(s, t)} \sim C_{P^{(3,2)}(s', t')} \iff (s, t) = (s', t')$
for $0 < s \le t$, $0 < s' \le t'$, and $\gcd(s, t) = \gcd(s', t') = 1$ fails at $(1, 2)$ and
$(1, 14)$. -/
theorem not_paper_prop_523_zmod13 (F : Type*) [Field F] [Fintype F] (hq : Fintype.card F = 13) :
    ¬ (∀ s t s' t' : ℤ,
      0 < s → s ≤ t → 0 < s' → s' ≤ t' →
      Nat.gcd s.natAbs t.natAbs = 1 → Nat.gcd s'.natAbs t'.natAbs = 1 →
      (IsMonomialEquivalent
        (toricCode F (polytope32Vertices s t))
        (toricCode F (polytope32Vertices s' t')) ↔ (s = s' ∧ t = t'))) := by
  intro hall
  have hiff := hall 1 2 1 14 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have heq : IsMonomialEquivalent
      (toricCode F (polytope32Vertices 1 2))
      (toricCode F (polytope32Vertices 1 14)) :=
    isMonomialEquivalent_polytope32_of_mod F (by decide) (by decide)
      ⟨0, by ring⟩ ⟨-1, by rw [hq]; norm_num⟩
  have hpair := hiff.mp heq
  omega

/-- **Concrete in-box witness for Erratum 3 ($\mathbb{F}_{13}$)**: over any finite field $F$ of
cardinality $13$, the in-box coprime pairs $(1, 3)$ and $(3, 8)$ in $[0, 11]^3$ furnish monomially
equivalent toric codes $C_{P^{(3,2)}(1, 3)} \sim C_{P^{(3,2)}(3, 8)}$ via the unimodular shear
$(1, 3) \mapsto (3, -4) \equiv (3, 8) \pmod{12}$. -/
theorem isMonomialEquivalent_polytope32_inbox_zmod13 (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = 13) :
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices 1 3))
      (toricCode F (polytope32Vertices 3 8)) := by
  apply isMonomialEquivalent_polytope32_of_s3s2Orbit F (by decide) (by decide)
  rw [hq]; decide

/-- **Erratum 3 in-box $[0, q - 2]^3$ refutation ($S_3 \times S_2$ shear, $\mathbb{F}_{13}$)**:
over any finite field $F$ of cardinality $13$, the preprint's claim that
$C_{P^{(3,2)}(s, t)} \sim C_{P^{(3,2)}(s', t')} \iff (s, t) = (s', t')$ is false even on the
canonical in-box coprime parameter space $0 < s \le t \le q - 2$, witnessed by $(1, 3)$ and
$(3, 8)$. -/
theorem not_paper_prop_523_inbox_zmod13 (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = 13) :
    ¬ (∀ s t s' t' : ℤ,
      0 < s → s ≤ t → t ≤ (Fintype.card F : ℤ) - 2 →
      0 < s' → s' ≤ t' → t' ≤ (Fintype.card F : ℤ) - 2 →
      Nat.gcd s.natAbs t.natAbs = 1 → Nat.gcd s'.natAbs t'.natAbs = 1 →
      (IsMonomialEquivalent
        (toricCode F (polytope32Vertices s t))
        (toricCode F (polytope32Vertices s' t')) ↔ (s = s' ∧ t = t'))) := by
  intro hall
  have hiff := hall 1 3 3 8 (by decide) (by decide) (by omega)
    (by decide) (by decide) (by omega) (by decide) (by decide)
  have heq := hiff.mp (isMonomialEquivalent_polytope32_inbox_zmod13 F hq)
  omega

/-- **Erratum 3 boundary-inversion witness ($\mathbb{F}_8$)**: over any finite field $F$ of
cardinality $8$ (where $q - 1 = 7$), the in-box pairs $(s, t) = (2, 5)$ and $(s', t') = (3, 4)$ in
$[0, 6]^3$ satisfy $\gcd(2, 5) = \gcd(3, 4) = 1$ and lie outside each other's $12$-element
$S_3 \times S_2$ unimodular symmetry orbit modulo $7$, yet $C_{P^{(3,2)}(2, 5)}$ and
$C_{P^{(3,2)}(3, 4)}$ are monomially equivalent via `isMonomialEquivalent_polytope32_antiDiag_inv`
since $2 + 5 = 3 + 4 = 7$ and $2 \cdot 3 + 1 = 7$. -/
theorem not_s3s2Orbit_polytope32_card8 (F : Type*) [Field F] [Fintype F]
    (hq : Fintype.card F = 8) :
    ¬ Polytope32S3S2Orbit (Fintype.card F - 1) 2 5 3 4 ∧
    IsMonomialEquivalent
      (toricCode F (polytope32Vertices 2 5))
      (toricCode F (polytope32Vertices 3 4)) := by
  refine ⟨by rw [hq]; decide, ?_⟩
  rw [isMonomialEquivalent_polytope32_iff F (by omega) (by decide) (by decide)
    (by decide) (by decide)]
  right
  refine ⟨2, 3, ?_, ?_, ?_⟩
  · rw [hq]; decide
  · rw [hq]; decide
  · rw [hq]; decide

end NecessityAndIff

end

end Papers.arxiv_2103_16763
