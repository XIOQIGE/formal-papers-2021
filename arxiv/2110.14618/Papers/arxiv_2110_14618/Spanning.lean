module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang-An Nguyen, "The
   $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid Torus",
   arXiv:2110.14618, https://arxiv.org/abs/2110.14618. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14618.CoreExpansion
public import Papers.arxiv_2110_14618.Heegaard
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Spanning Set Theorem for the $\mathfrak{gl}_2$-Skein Module of Lens Spaces

This module completes the proof of the finite spanning set theorem for the $\mathfrak{gl}_2$-skein
module of lens spaces $L(p, q)$ from Hoang-An Nguyen, *The $\mathfrak{gl}_2$-Skein Module of Lens
Spaces via the Torus and Solid Torus* (`arXiv:2110.14618`, Section 5, Theorem ``,
and the Abstract cardinality bound), proved under standard Lean axioms:

1. **Bounded-core arbitrary-wedge reduction**:
   showing that $(i) * \wedge^{(j)} \otimes 1$ lies in both `spanTildeV` and `spanV` whenever
   $|i| \le \lfloor p / 2 \rfloor$ and $j \in \mathbb{Z}$ is arbitrary, and consequently that
   $x_{M, N} * y_{R', S'} \otimes 1 \in \tilde{V}$ whenever $|M| \le \lfloor p / 2 \rfloor$.
2. **Main reduction lemma (`main_lemma`)**:
   proving $x_{am + kp, bm + kq} * y_{ar + ps, br + qs} \otimes 1 \in \tilde{V}$ for all
   $m, k, r, s \in \mathbb{Z}$ over any commutative ring $R$ with $t \in R^\times$.
3. **Core-to-projection expansion in the lens space (`lemma_lexpression`)**:
   expressing $(n_1) * \wedge^{(n_2)} \otimes 1$ as $x_{ma + kp, mb + kq} * y_{ra + ps, br + qs}
   \otimes c$ plus a finite combination of strictly lower core-degree terms.
4. **Spanning set theorem, finite dimensionality, cardinality bound, and concrete witness**:
   proving `spanV = ⊤`, the explicit finite spanning set `lensSpanningFinset` of cardinality at
   most $(\lfloor p / 2 \rfloor + 1)(2 \lfloor p / 2 \rfloor + 1)$, finite dimensionality and the
   dimension bound over $\mathbb{C}(t) = \mathrm{RatFunc}\,\mathbb{C}$, and a concrete witness on
   the lens space $L(5, 2)$.

## Main declarations

- `Papers.arxiv_2110_14618.core_mul_wedge_mem_spanTildeV_of_abs_le`,
  `Papers.arxiv_2110_14618.projX_mul_projY_mem_spanTildeV_of_abs_le`
- `Papers.arxiv_2110_14618.main_lemma`
- `Papers.arxiv_2110_14618.lemma_lexpression`,
  `Papers.arxiv_2110_14618.lemma_lexpression_ratFunc`
- `Papers.arxiv_2110_14618.core_mul_wedge_mem_spanTildeV`,
  `Papers.arxiv_2110_14618.spanTildeV_le_spanV`
- `Papers.arxiv_2110_14618.lens_skein_span_eq_top`,
  `Papers.arxiv_2110_14618.lens_skein_span_eq_top_ratFunc`
- `Papers.arxiv_2110_14618.lensSpanningFinset`,
  `Papers.arxiv_2110_14618.span_lensSpanningFinset_eq_top`,
  `Papers.arxiv_2110_14618.card_lensSpanningFinset_le`,
  `Papers.arxiv_2110_14618.lens_skein_finite_ratFunc`,
  `Papers.arxiv_2110_14618.lens_skein_finrank_le_ratFunc`
- `Papers.arxiv_2110_14618.lens_5_2_gluing_det`,
  `Papers.arxiv_2110_14618.lens_5_2_finrank_le`,
  `Papers.arxiv_2110_14618.lens_5_2_dehnFilling`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.14618`):
- Abstract (`main.tex:155`): `lensSpanningFinset`, `card_lensSpanningFinset_le`,
  `lens_skein_finrank_le_ratFunc`.
- Theorem `` (`main.tex:323-330`, proved `main.tex:1852-1878`):
  `core_mul_wedge_mem_spanTildeV`, `spanTildeV_le_spanV`, `lens_skein_span_eq_top`,
  `lens_skein_span_eq_top_ratFunc`.
- Lemma `` (`main.tex:1482-1487`, proved `main.tex:1622-1747`): `main_lemma`.
- Lemma `` / Equation `` (`main.tex:1490-1498`, proved
  `main.tex:1830-1849`): `lemma_lexpression`, `lemma_lexpression_ratFunc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_14618

open KnotTheory

/-! ### 1. Bounded-Core Arbitrary-Wedge Membership in $\tilde{V}$ and $V$ -/

section BoundedCore

variable (R : Type*) [CommRing R] (t : Rˣ)

private theorem lensTmul_units_smul_left (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (u : Rˣ) (x y : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet (u • x) y = u • lensTmul R t γ hdet x y := by
  rw [Units.smul_def, Units.smul_def, lensTmul_smul_left]

private theorem units_smul_mem {γ : Matrix (Fin 2) (Fin 2) ℤ} {hdet : γ.det = -1}
    {S : Submodule R (GL2LensSkein R t γ hdet)} (u : Rˣ) {z : GL2LensSkein R t γ hdet}
    (hz : z ∈ S) : u • z ∈ S := by
  rw [Units.smul_def]
  exact Submodule.smul_mem S (u : R) hz

private theorem units_smul_smul_torus' (u : Rˣ) (A : GL2TorusSkein R t)
    (v : GL2SolidTorusSkein R) :
    (u • A) • v = u • (A • v) := by
  rw [Units.smul_def, Units.smul_def, smul_assoc]

private theorem wedge_eq_unit_smul_projY (r s : ℤ) :
    GL2SolidTorusSkein.wedge R r = (t ^ (2 * r * s) : Rˣ) • projY R t r s := by
  rw [projY_def, GL2SolidTorusSkein.proj_wedge, smul_smul, ← zpow_add]
  have hzero : 2 * r * s + -2 * r * s = 0 := by ring
  rw [hzero, zpow_zero, one_smul]

private theorem core_mul_wedge_eq_abs (i j : ℤ) :
    GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j =
      GL2SolidTorusSkein.core R |i| *
        GL2SolidTorusSkein.wedge R (if 0 ≤ i then j else i + j) := by
  split_ifs with hi
  · rw [abs_of_nonneg hi]
  · rw [abs_of_neg (lt_of_not_ge hi)]
    have hneg : GL2SolidTorusSkein.core R (-i) * GL2SolidTorusSkein.wedge R i =
        GL2SolidTorusSkein.core R i := by
      simpa using GL2SolidTorusSkein.core_mul_wedge_neg R (-i)
    rw [← hneg, mul_assoc, GL2SolidTorusSkein.wedge_mul_wedge]

private theorem lensTmul_one_mem_of_coreDegreeLt
    {γ : Matrix (Fin 2) (Fin 2) ℤ} {hdet : γ.det = -1}
    {S : Submodule R (GL2LensSkein R t γ hdet)} {d : ℕ}
    (hgen : ∀ i j : ℤ, |i| < (d : ℤ) →
      lensTmul R t γ hdet (GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j) 1 ∈ S)
    {u : GL2SolidTorusSkein R} (hu : u ∈ coreDegreeLt R d) :
    lensTmul R t γ hdet u 1 ∈ S := by
  rw [coreDegreeLt_def] at hu
  refine Submodule.span_induction (p := fun x _ ↦ lensTmul R t γ hdet x 1 ∈ S) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, j, hi, rfl⟩
    exact hgen i j hi
  · rw [lensTmul_zero_left]
    exact Submodule.zero_mem S
  · intro x y _ _ hx hy
    rw [lensTmul_add_left]
    exact Submodule.add_mem S hx hy
  · intro c x _ hx
    rw [lensTmul_smul_left]
    exact Submodule.smul_mem S c hx

private theorem lensTmul_one_mem_of_coreDegreeLe
    {γ : Matrix (Fin 2) (Fin 2) ℤ} {hdet : γ.det = -1}
    {S : Submodule R (GL2LensSkein R t γ hdet)} {d : ℕ}
    (hgen : ∀ i j : ℤ, |i| ≤ (d : ℤ) →
      lensTmul R t γ hdet (GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j) 1 ∈ S)
    {u : GL2SolidTorusSkein R} (hu : u ∈ coreDegreeLe R d) :
    lensTmul R t γ hdet u 1 ∈ S := by
  rw [← coreDegreeLt_succ_eq_coreDegreeLe] at hu
  exact lensTmul_one_mem_of_coreDegreeLt R t (fun i j hi ↦ hgen i j (by omega)) hu

private theorem reduce_wedge_only_exists {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) (j : ℤ) :
    ∃ (j₀ : ℤ) (η : ℤ), |j₀| ≤ ((p / 2 : ℕ) : ℤ) ∧
      lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet (GL2SolidTorusSkein.wedge R j) 1 =
        (t ^ η : Rˣ) •
          lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet (GL2SolidTorusSkein.wedge R j₀) 1 := by
  obtain ⟨r, s, hj⟩ := gluing_coprime_linear_comb a (p : ℤ) b q hdet j
  obtain ⟨s₀, hs₀⟩ := razvan_numbers_exists hp a r
  have hj' : j = a * r + (p : ℤ) * s := by linarith
  set j₀ : ℤ := a * r + (p : ℤ) * s₀
  have hj₀ : |j₀| ≤ ((p / 2 : ℕ) : ℤ) := by
    have heq : j₀ = r * a + (p : ℤ) * s₀ := by dsimp only [j₀]; ring
    rwa [heq]
  obtain ⟨η₁, hη₁⟩ := reduce_projY_only_in_lens R t a (p : ℤ) b q hdet r s s₀
  refine ⟨j₀, 2 * j * (b * r + q * s) + η₁ + (-2 * j₀ * (b * r + q * s₀)), hj₀, ?_⟩
  rw [wedge_eq_unit_smul_projY R t j (b * r + q * s), hj',
    lensTmul_units_smul_left, hη₁, projY_def, GL2SolidTorusSkein.proj_wedge,
    lensTmul_units_smul_left, smul_smul, smul_smul, ← zpow_add, ← zpow_add]

private theorem reduce_projX_mul_wedge_exists {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) (M N j : ℤ) :
    ∃ (j₀ : ℤ) (η : ℤ), |j₀| ≤ ((p / 2 : ℕ) : ℤ) ∧
      lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
          (projX R t M N * GL2SolidTorusSkein.wedge R j) 1 =
        (t ^ η : Rˣ) •
          lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
            (projX R t M N * GL2SolidTorusSkein.wedge R j₀) 1 := by
  obtain ⟨r, s, hj⟩ := gluing_coprime_linear_comb a (p : ℤ) b q hdet j
  obtain ⟨s₀, hs₀⟩ := razvan_numbers_exists hp a r
  have hj' : j = a * r + (p : ℤ) * s := by linarith
  set j₀ : ℤ := a * r + (p : ℤ) * s₀
  have hj₀ : |j₀| ≤ ((p / 2 : ℕ) : ℤ) := by
    have heq : j₀ = r * a + (p : ℤ) * s₀ := by dsimp only [j₀]; ring
    rwa [heq]
  obtain ⟨η₁, hη₁⟩ := reduce_projY_in_lens R t a (p : ℤ) b q hdet M N r s s₀
  refine ⟨j₀, 2 * j * (b * r + q * s) + η₁ + (-2 * j₀ * (b * r + q * s₀)), hj₀, ?_⟩
  have hL : projX R t M N * GL2SolidTorusSkein.wedge R j =
      (t ^ (2 * j * (b * r + q * s)) : Rˣ) •
        (projX R t M N * projY R t (a * r + (p : ℤ) * s) (b * r + q * s)) := by
    rw [wedge_eq_unit_smul_projY R t j (b * r + q * s), hj', Units.smul_def, Units.smul_def,
      mul_smul_comm]
  have hR : projX R t M N * projY R t j₀ (b * r + q * s₀) =
      (t ^ (-2 * j₀ * (b * r + q * s₀)) : Rˣ) •
        (projX R t M N * GL2SolidTorusSkein.wedge R j₀) := by
    rw [projY_def, GL2SolidTorusSkein.proj_wedge, Units.smul_def, Units.smul_def, mul_smul_comm]
  rw [hL, lensTmul_units_smul_left, hη₁, show a * r + (p : ℤ) * s₀ = j₀ from rfl, hR,
    lensTmul_units_smul_left, smul_smul, smul_smul, ← zpow_add, ← zpow_add]

private theorem core_mul_wedge_mem_of_nonneg_bounds
    {p : ℕ} (hp : 0 < p) (a b q : ℤ) (hdet : (gluingMatrix a (p : ℤ) b q).det = -1)
    {S : Submodule R (GL2LensSkein R t (gluingMatrix a (p : ℤ) b q) hdet)}
    (hS : ∀ n m : ℤ, 0 ≤ n → n ≤ ((p / 2 : ℕ) : ℤ) →
      -((p / 2 : ℕ) : ℤ) ≤ m → m ≤ ((p / 2 : ℕ) : ℤ) →
      lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
        (GL2SolidTorusSkein.core R n * GL2SolidTorusSkein.wedge R m) 1 ∈ S) :
    ∀ (d : ℕ) (i j : ℤ), i.natAbs = d → |i| ≤ ((p / 2 : ℕ) : ℤ) →
      lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
        (GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j) 1 ∈ S := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i j hid hi
    rw [core_mul_wedge_eq_abs R i j]
    set n : ℤ := |i|
    set m : ℤ := if 0 ≤ i then j else i + j
    have hn0 : 0 ≤ n := abs_nonneg i
    have hnle : n ≤ ((p / 2 : ℕ) : ℤ) := hi
    have hnat : n.natAbs = d := by
      dsimp only [n]
      rw [Int.natAbs_abs, hid]
    by_cases hne : n = 0
    · rw [hne, GL2SolidTorusSkein.core_zero, one_mul]
      obtain ⟨m₀, η, hm₀, hred⟩ := reduce_wedge_only_exists R t hp a b q hdet m
      rw [hred]
      refine units_smul_mem R t _ ?_
      have h0 : GL2SolidTorusSkein.wedge R m₀ =
          GL2SolidTorusSkein.core R 0 * GL2SolidTorusSkein.wedge R m₀ := by
        rw [GL2SolidTorusSkein.core_zero, one_mul]
      rw [h0]
      have hm₀' := abs_le.mp hm₀
      exact hS 0 m₀ (le_refl 0) (by positivity) hm₀'.1 hm₀'.2
    · have hsub : GL2SolidTorusSkein.core R n - projX R t n 0 ∈ coreDegreeLt R d := by
        rw [← hnat]
        exact core_sub_projX_zero_mem_coreDegreeLt R t hne
      have hlower : ∀ l : ℤ,
          (GL2SolidTorusSkein.core R n - projX R t n 0) * GL2SolidTorusSkein.wedge R l ∈
            coreDegreeLt R d := by
        intro l
        rw [mul_comm]
        exact wedge_mul_mem_coreDegreeLt R l hsub
      have hlt_mem : ∀ u ∈ coreDegreeLt R d,
          lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet u 1 ∈ S := by
        intro u hu
        refine lensTmul_one_mem_of_coreDegreeLt R t (fun i' j' hi' ↦ ?_) hu
        have hlt : i'.natAbs < d := by
          rw [← Int.natCast_natAbs] at hi'
          omega
        have hi'le : |i'| ≤ ((p / 2 : ℕ) : ℤ) := by
          have : (d : ℤ) = n := by
            rw [← hnat]
            exact Int.natAbs_of_nonneg hn0
          omega
        exact ih i'.natAbs hlt i' j' rfl hi'le
      have hsplit₁ : GL2SolidTorusSkein.core R n * GL2SolidTorusSkein.wedge R m =
          projX R t n 0 * GL2SolidTorusSkein.wedge R m +
            (GL2SolidTorusSkein.core R n - projX R t n 0) * GL2SolidTorusSkein.wedge R m := by
        ring
      rw [hsplit₁, lensTmul_add_left]
      refine Submodule.add_mem S ?_ (hlt_mem _ (hlower m))
      obtain ⟨m₀, η, hm₀, hred⟩ := reduce_projX_mul_wedge_exists R t hp a b q hdet n 0 m
      rw [hred]
      refine units_smul_mem R t _ ?_
      have hsplit₂ : projX R t n 0 * GL2SolidTorusSkein.wedge R m₀ =
          GL2SolidTorusSkein.core R n * GL2SolidTorusSkein.wedge R m₀ -
            (GL2SolidTorusSkein.core R n - projX R t n 0) * GL2SolidTorusSkein.wedge R m₀ := by
        ring
      rw [hsplit₂, lensTmul_sub_left]
      have hm₀' := abs_le.mp hm₀
      exact Submodule.sub_mem S (hS n m₀ hn0 hnle hm₀'.1 hm₀'.2) (hlt_mem _ (hlower m₀))

/-- For every $i, j \in \mathbb{Z}$ with $|i| \le \lfloor p / 2 \rfloor$, the element
$(i) * \wedge^{(j)} \otimes 1$ lies in the bounded spanning submodule `spanTildeV`. -/
theorem core_mul_wedge_mem_spanTildeV_of_abs_le
    {p : ℕ} (hp : 0 < p) (a b q : ℤ) (hdet : (gluingMatrix a (p : ℤ) b q).det = -1)
    {i : ℤ} (hi : |i| ≤ ((p / 2 : ℕ) : ℤ)) (j : ℤ) :
    lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
      (GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j) 1 ∈
      spanTildeV R t (gluingMatrix a (p : ℤ) b q) hdet p :=
  core_mul_wedge_mem_of_nonneg_bounds R t hp a b q hdet
    (fun n m hn0 hnle hm₁ hm₂ ↦
      mem_spanTildeV_of_bounds R t (gluingMatrix a (p : ℤ) b q) hdet
        (by linarith) hnle hm₁ hm₂)
    i.natAbs i j rfl hi

/-- Whenever $|M| \le \lfloor p / 2 \rfloor$, the product $x_{M, N} * y_{R', S'} \otimes 1$ lies
in the bounded spanning submodule `spanTildeV` for all $N, R', S' \in \mathbb{Z}$. -/
theorem projX_mul_projY_mem_spanTildeV_of_abs_le
    {p : ℕ} (hp : 0 < p) (a b q : ℤ) (hdet : (gluingMatrix a (p : ℤ) b q).det = -1)
    {M : ℤ} (hM : |M| ≤ ((p / 2 : ℕ) : ℤ)) (N R' S' : ℤ) :
    lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
      (projX R t M N * projY R t R' S') 1 ∈
      spanTildeV R t (gluingMatrix a (p : ℤ) b q) hdet p := by
  have hMnat : M.natAbs ≤ p / 2 := by
    rw [← Int.natCast_natAbs] at hM
    exact Int.ofNat_le.mp hM
  have hx : projX R t M N ∈ coreDegreeLe R (p / 2) :=
    coreDegreeLe_mono R hMnat (projX_mem_coreDegreeLe R t M N)
  have hxy : projX R t M N * projY R t R' S' =
      (t ^ (-2 * R' * S') : Rˣ) • (GL2SolidTorusSkein.wedge R R' * projX R t M N) := by
    rw [projY_def, GL2SolidTorusSkein.proj_wedge, Units.smul_def, Units.smul_def, mul_smul_comm,
      mul_comm (projX R t M N)]
  rw [hxy, lensTmul_units_smul_left]
  refine units_smul_mem R t _ ?_
  exact lensTmul_one_mem_of_coreDegreeLe R t
    (fun i j hi ↦ core_mul_wedge_mem_spanTildeV_of_abs_le R t hp a b q hdet hi j)
    (wedge_mul_mem_coreDegreeLe R R' hx)

end BoundedCore

/-! ### 2. Main Reduction Lemma (`main_lemma`) -/

section MainLemma

variable (R : Type*) [CommRing R] (t : Rˣ)

private theorem curve_smul_projY_eq_unit_smul (M N R' S' : ℤ) :
    GL2TorusSkein.curve R t M N • projY R t R' S' =
      (t ^ (-(2 * R' * N)) : Rˣ) • (projX R t M N * projY R t R' S') := by
  rw [pull_x R t M N R' S', smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]

private theorem wedge_smul_projX_eq_unit_smul (M N R' S' : ℤ) :
    GL2TorusSkein.wedge R t R' S' • projX R t M N =
      (t ^ (-(2 * M * S')) : Rˣ) • (projX R t M N * projY R t R' S') := by
  rw [pull_y R t M N R' S', smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]

private theorem wedge_mul_curve_smul_projY_eq (a b M N R' S' : ℤ) :
    ∃ η : ℤ,
      (GL2TorusSkein.wedge R t a b * GL2TorusSkein.curve R t M N) • projY R t R' S' =
        (t ^ η : Rˣ) • (projX R t M N * projY R t (a + R') (b + S')) := by
  set e₁ : ℤ := 2 * (M * S' - N * R')
  set e₂ : ℤ := 2 * (a * S' - b * R')
  set e₃ : ℤ := -(2 * M * (b + S'))
  refine ⟨e₁ + e₂ + e₃, ?_⟩
  calc
    (GL2TorusSkein.wedge R t a b * GL2TorusSkein.curve R t M N) • projY R t R' S'
        = (GL2TorusSkein.wedge R t a b *
            (GL2TorusSkein.curve R t M N * GL2TorusSkein.wedge R t R' S')) •
            (1 : GL2SolidTorusSkein R) := by
          rw [projY_def, GL2SolidTorusSkein.proj_apply, ← mul_smul, mul_assoc]
    _ = (GL2TorusSkein.wedge R t a b *
          ((t ^ e₁ : Rˣ) • (GL2TorusSkein.wedge R t R' S' * GL2TorusSkein.curve R t M N))) •
          (1 : GL2SolidTorusSkein R) := by
          rw [GL2TorusSkein.curve_mul_wedge]
    _ = (t ^ e₁ : Rˣ) •
          (((GL2TorusSkein.wedge R t a b * GL2TorusSkein.wedge R t R' S') *
            GL2TorusSkein.curve R t M N) • (1 : GL2SolidTorusSkein R)) := by
          rw [Units.smul_def, mul_smul_comm, ← Units.smul_def, units_smul_smul_torus', mul_assoc]
    _ = (t ^ e₁ : Rˣ) •
          ((((t ^ e₂ : Rˣ) • GL2TorusSkein.wedge R t (a + R') (b + S')) *
            GL2TorusSkein.curve R t M N) • (1 : GL2SolidTorusSkein R)) := by
          rw [GL2TorusSkein.wedge_mul_wedge]
    _ = (t ^ e₁ : Rˣ) • ((t ^ e₂ : Rˣ) •
          (GL2TorusSkein.wedge R t (a + R') (b + S') • projX R t M N)) := by
          rw [Units.smul_def (t ^ e₂ : Rˣ), smul_mul_assoc, ← Units.smul_def (t ^ e₂ : Rˣ),
            units_smul_smul_torus', mul_smul, ← GL2SolidTorusSkein.proj_apply, ← projX_def]
    _ = (t ^ (e₁ + e₂ + e₃) : Rˣ) • (projX R t M N * projY R t (a + R') (b + S')) := by
          rw [wedge_smul_projX_eq_unit_smul, smul_smul, smul_smul, ← zpow_add, ← zpow_add]

private theorem projX_mul_projY_neg_eq (M N R' S' : ℤ) :
    ∃ η : ℤ,
      projX R t M N * projY R t R' S' =
        (t ^ η : Rˣ) • (projX R t (-M) (-N) * projY R t (M + R') (N + S')) := by
  set e₁ : ℤ := 2 * R' * N
  set e₂ : ℤ := 2 * (M * S' - N * R')
  set e₃ : ℤ := -(2 * (M + R') * (-N))
  have hneg : GL2TorusSkein.curve R t M N =
      GL2TorusSkein.curve R t (-M) (-N) * GL2TorusSkein.wedge R t M N := by
    have h := GL2TorusSkein.curve_mul_wedge_neg R t (-M) (-N)
    simpa [neg_neg] using h.symm
  refine ⟨e₁ + e₂ + e₃, ?_⟩
  calc
    projX R t M N * projY R t R' S'
        = (t ^ e₁ : Rˣ) • (GL2TorusSkein.curve R t M N • projY R t R' S') :=
          pull_x R t M N R' S'
    _ = (t ^ e₁ : Rˣ) •
          ((GL2TorusSkein.curve R t (-M) (-N) *
            (GL2TorusSkein.wedge R t M N * GL2TorusSkein.wedge R t R' S')) •
            (1 : GL2SolidTorusSkein R)) := by
          rw [hneg, projY_def, GL2SolidTorusSkein.proj_apply, ← mul_smul, mul_assoc]
    _ = (t ^ e₁ : Rˣ) •
          ((GL2TorusSkein.curve R t (-M) (-N) *
            ((t ^ e₂ : Rˣ) • GL2TorusSkein.wedge R t (M + R') (N + S'))) •
            (1 : GL2SolidTorusSkein R)) := by
          rw [GL2TorusSkein.wedge_mul_wedge]
    _ = (t ^ e₁ : Rˣ) • ((t ^ e₂ : Rˣ) •
          (GL2TorusSkein.curve R t (-M) (-N) • projY R t (M + R') (N + S'))) := by
          rw [Units.smul_def (t ^ e₂ : Rˣ), mul_smul_comm, ← Units.smul_def (t ^ e₂ : Rˣ),
            units_smul_smul_torus', mul_smul, ← GL2SolidTorusSkein.proj_apply, ← projY_def]
    _ = (t ^ (e₁ + e₂ + e₃) : Rˣ) • (projX R t (-M) (-N) * projY R t (M + R') (N + S')) := by
          rw [curve_smul_projY_eq_unit_smul, smul_smul, smul_smul, ← zpow_add, ← zpow_add]

private theorem main_lemma_nat {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) :
    ∀ (m : ℕ) (k r s : ℤ),
      lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
        (projX R t (a * (m : ℤ) + k * (p : ℤ)) (b * (m : ℤ) + k * q) *
          projY R t (a * r + (p : ℤ) * s) (b * r + q * s)) 1 ∈
        spanTildeV R t (gluingMatrix a (p : ℤ) b q) hdet p := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k r s
    set γ := gluingMatrix a (p : ℤ) b q
    set R' : ℤ := a * r + (p : ℤ) * s
    set S' : ℤ := b * r + q * s
    match m with
    | 0 =>
      rw [Nat.cast_zero, mul_zero, zero_add, mul_zero, zero_add, pull_x,
        lensTmul_units_smul_left]
      refine units_smul_mem R t _ ?_
      have h1 : γ 0 0 * 0 + γ 0 1 * k = k * (p : ℤ) := by
        dsimp only [γ]; simp [mul_comm]
      have h2 : γ 1 0 * 0 + γ 1 1 * k = k * q := by
        dsimp only [γ]; simp [mul_comm]
      rw [← h1, ← h2, ← balance_curve, ← GL2SolidTorusSkein.proj_apply,
        GL2SolidTorusSkein.proj_curve_zero_left, lensTmul_add_right,
        lensTmul_smul_right, lensTmul_smul_right]
      have hy : lensTmul R t γ hdet (projY R t R' S') 1 ∈ spanTildeV R t γ hdet p := by
        rw [projY_def, GL2SolidTorusSkein.proj_wedge, lensTmul_units_smul_left]
        refine units_smul_mem R t _ ?_
        have h0 : GL2SolidTorusSkein.wedge R R' =
            GL2SolidTorusSkein.core R 0 * GL2SolidTorusSkein.wedge R R' := by
          rw [GL2SolidTorusSkein.core_zero, one_mul]
        rw [h0]
        exact core_mul_wedge_mem_spanTildeV_of_abs_le R t hp a b q hdet
          (by simp only [abs_zero]; positivity) R'
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hy)
    | 1 =>
      rw [Nat.cast_one, mul_one, mul_one]
      obtain ⟨k₀, hk₀⟩ := razvan_numbers_exists hp a 1
      have hk₀' : |a + k₀ * (p : ℤ)| ≤ ((p / 2 : ℕ) : ℤ) := by
        rwa [one_mul, mul_comm (p : ℤ) k₀] at hk₀
      rw [pull_x, lensTmul_units_smul_left]
      refine units_smul_mem R t _ ?_
      rw [reducing_ab_curve R t a (p : ℤ) b q hdet k (projY R t R' S')]
      refine units_smul_mem R t _ ?_
      have hstep0 := reducing_ab_curve R t a (p : ℤ) b q hdet k₀ (projY R t R' S')
      have hinv : lensTmul R t γ hdet (GL2TorusSkein.curve R t a b • projY R t R' S') 1 =
          (t ^ (-k₀) : Rˣ) •
            lensTmul R t γ hdet
              (GL2TorusSkein.curve R t (a + k₀ * (p : ℤ)) (b + k₀ * q) • projY R t R' S') 1 := by
        rw [hstep0, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
      rw [hinv, curve_smul_projY_eq_unit_smul, lensTmul_units_smul_left]
      exact units_smul_mem R t _ (units_smul_mem R t _
        (projX_mul_projY_mem_spanTildeV_of_abs_le R t hp a b q hdet hk₀' _ _ _))
    | m' + 2 =>
      obtain ⟨k₀, hk₀⟩ := razvan_numbers_exists hp a ((m' + 2 : ℕ) : ℤ)
      have hk₀' : |a * ((m' + 2 : ℕ) : ℤ) + k₀ * (p : ℤ)| ≤ ((p / 2 : ℕ) : ℤ) := by
        have heq : a * ((m' + 2 : ℕ) : ℤ) + k₀ * (p : ℤ) =
            ((m' + 2 : ℕ) : ℤ) * a + (p : ℤ) * k₀ := by ring
        rwa [heq]
      set A : ℤ := a + (k - k₀) * (p : ℤ)
      set B : ℤ := b + (k - k₀) * q
      set C : ℤ := a * ((m' + 1 : ℕ) : ℤ) + k₀ * (p : ℤ)
      set D : ℤ := b * ((m' + 1 : ℕ) : ℤ) + k₀ * q
      have hAC : A + C = a * ((m' + 2 : ℕ) : ℤ) + k * (p : ℤ) := by
        dsimp only [A, C]; push_cast; ring
      have hBD : B + D = b * ((m' + 2 : ℕ) : ℤ) + k * q := by
        dsimp only [B, D]; push_cast; ring
      have hCA : C - A = a * (m' : ℤ) + (2 * k₀ - k) * (p : ℤ) := by
        dsimp only [A, C]; push_cast; ring
      have hDB : D - B = b * (m' : ℤ) + (2 * k₀ - k) * q := by
        dsimp only [B, D]; push_cast; ring
      have haC : a + C = a * ((m' + 2 : ℕ) : ℤ) + k₀ * (p : ℤ) := by
        dsimp only [C]; push_cast; ring
      have hbD : b + D = b * ((m' + 2 : ℕ) : ℤ) + k₀ * q := by
        dsimp only [D]; push_cast; ring
      have hCa : C - a = a * (m' : ℤ) + k₀ * (p : ℤ) := by
        dsimp only [C]; push_cast; ring
      have hDb : D - b = b * (m' : ℤ) + k₀ * q := by
        dsimp only [D]; push_cast; ring
      have haR' : a + R' = a * (r + 1) + (p : ℤ) * s := by dsimp only [R']; ring
      have hbS' : b + S' = b * (r + 1) + q * s := by dsimp only [S']; ring
      have hsplit : GL2TorusSkein.curve R t (A + C) (B + D) =
          GL2TorusSkein.curve R t A B * GL2TorusSkein.curve R t C D -
            GL2TorusSkein.wedge R t A B * GL2TorusSkein.curve R t (C - A) (D - B) :=
        eq_sub_of_add_eq (frohman_gelca_adj R t A B C D).symm
      rw [pull_x, lensTmul_units_smul_left]
      refine units_smul_mem R t _ ?_
      rw [← hAC, ← hBD, hsplit, sub_smul, lensTmul_sub_left]
      refine Submodule.sub_mem _ ?_ ?_
      · -- First term: `(curve A B * curve C D) • projY R' S' ⊗ 1`
        rw [mul_smul]
        change lensTmul R t γ hdet
          (GL2TorusSkein.curve R t (a + (k - k₀) * (p : ℤ)) (b + (k - k₀) * q) •
            (GL2TorusSkein.curve R t C D • projY R t R' S')) 1 ∈ _
        rw [reducing_ab_curve R t a (p : ℤ) b q hdet (k - k₀)]
        refine units_smul_mem R t _ ?_
        rw [← mul_smul, frohman_gelca_adj R t a b C D, add_smul, lensTmul_add_left]
        refine Submodule.add_mem _ ?_ ?_
        · rw [haC, hbD, curve_smul_projY_eq_unit_smul, lensTmul_units_smul_left]
          exact units_smul_mem R t _
            (projX_mul_projY_mem_spanTildeV_of_abs_le R t hp a b q hdet hk₀' _ _ _)
        · obtain ⟨η₁, hη₁⟩ := wedge_mul_curve_smul_projY_eq R t a b (C - a) (D - b) R' S'
          rw [hη₁, hCa, hDb, haR', hbS', lensTmul_units_smul_left]
          exact units_smul_mem R t _ (ih m' (by omega) k₀ (r + 1) s)
      · -- Second term: `(wedge A B * curve (C - A) (D - B)) • projY R' S' ⊗ 1`
        rw [mul_smul]
        change lensTmul R t γ hdet
          (GL2TorusSkein.wedge R t (a + (k - k₀) * (p : ℤ)) (b + (k - k₀) * q) •
            (GL2TorusSkein.curve R t (C - A) (D - B) • projY R t R' S')) 1 ∈ _
        rw [reducing_ab_wedge R t a (p : ℤ) b q hdet (k - k₀)]
        refine units_smul_mem R t _ ?_
        rw [← mul_smul]
        obtain ⟨η₂, hη₂⟩ := wedge_mul_curve_smul_projY_eq R t a b (C - A) (D - B) R' S'
        rw [hη₂, hCA, hDB, haR', hbS', lensTmul_units_smul_left]
        exact units_smul_mem R t _ (ih m' (by omega) (2 * k₀ - k) (r + 1) s)

/-- Main reduction lemma for lens-space skein modules: for all integers $m, k, r, s \in \mathbb{Z}$,
the projected product $x_{am + kp, bm + kq} * y_{ar + ps, br + qs} \otimes 1$ lies in the bounded
spanning submodule $\tilde{V}$. -/
theorem main_lemma {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) (m k r s : ℤ) :
    lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
      (projX R t (a * m + k * (p : ℤ)) (b * m + k * q) *
        projY R t (a * r + (p : ℤ) * s) (b * r + q * s)) 1 ∈
      spanTildeV R t (gluingMatrix a (p : ℤ) b q) hdet p := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    exact main_lemma_nat R t hp a b q hdet m k r s
  · set M : ℤ := a * m + k * (p : ℤ)
    set N : ℤ := b * m + k * q
    set R' : ℤ := a * r + (p : ℤ) * s
    set S' : ℤ := b * r + q * s
    obtain ⟨η, hη⟩ := projX_mul_projY_neg_eq R t M N R' S'
    rw [hη, lensTmul_units_smul_left]
    refine units_smul_mem R t _ ?_
    have hm' : 0 ≤ -m := by omega
    lift -m to ℕ using hm' with n hn
    have hM : -M = a * (n : ℤ) + (-k) * (p : ℤ) := by dsimp only [M]; rw [hn]; ring
    have hN : -N = b * (n : ℤ) + (-k) * q := by dsimp only [N]; rw [hn]; ring
    have hMR : M + R' = a * (m + r) + (p : ℤ) * (k + s) := by dsimp only [M, R']; ring
    have hNS : N + S' = b * (m + r) + q * (k + s) := by dsimp only [N, S']; ring
    rw [hM, hN, hMR, hNS]
    exact main_lemma_nat R t hp a b q hdet n (-k) (m + r) (k + s)

end MainLemma

/-! ### 3. Core-to-Projection Expansion in the Lens Space (`lemma_lexpression`) -/

section LExpression

variable (R : Type*) [CommRing R] (t : Rˣ)

private theorem lensTmul_sum_left {ι : Type*} (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (S : Finset ι) (f : ι → GL2SolidTorusSkein R) (v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet (∑ i ∈ S, f i) v = ∑ i ∈ S, lensTmul R t γ hdet (f i) v := by
  let φ : GL2SolidTorusSkein R →ₗ[R] GL2LensSkein R t γ hdet :=
    { toFun := fun u ↦ lensTmul R t γ hdet u v
      map_add' := fun u₁ u₂ ↦ lensTmul_add_left R t γ hdet u₁ u₂ v
      map_smul' := fun c u ↦ lensTmul_smul_left R t γ hdet c u v }
  exact map_sum φ f S

/-- Core-to-projection expansion lemma over any commutative ring $R$ with $2 \in R^\times$ and
$t \in R^\times$: every basis tensor $(n_1) * \wedge^{(n_2)} \otimes 1$ equals
$x_{ma + kp, mb + kq} * y_{ra + ps, rb + qs} \otimes c$ plus a finite $R$-linear combination of
strictly lower core-degree terms $(i) * \wedge^{(j)} \otimes 1$ with $-|n_1| < i < |n_1|$. -/
theorem lemma_lexpression (h2 : IsUnit (2 : R)) (p : ℕ) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) (n₁ n₂ : ℤ) :
    ∃ (m k r s : ℤ) (c : R) (S : Finset (ℤ × ℤ)) (coeff : ℤ × ℤ → R),
      (∀ idx ∈ S, -|n₁| < idx.1 ∧ idx.1 < |n₁|) ∧
      lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
          (GL2SolidTorusSkein.core R n₁ * GL2SolidTorusSkein.wedge R n₂) 1 =
        lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
          (projX R t (m * a + k * (p : ℤ)) (m * b + k * q) *
            projY R t (r * a + (p : ℤ) * s) (r * b + q * s)) (c • 1) +
        ∑ idx ∈ S, coeff idx •
          lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
            (GL2SolidTorusSkein.core R idx.1 * GL2SolidTorusSkein.wedge R idx.2) 1 := by
  set γ := gluingMatrix a (p : ℤ) b q
  obtain ⟨r, s, hn₂⟩ := gluing_coprime_linear_comb a (p : ℤ) b q hdet n₂
  have hn₂' : n₂ = r * a + (p : ℤ) * s := by linarith
  set R' : ℤ := r * a + (p : ℤ) * s
  set S' : ℤ := r * b + q * s
  have hwedge : GL2SolidTorusSkein.wedge R n₂ = (t ^ (2 * R' * S') : Rˣ) • projY R t R' S' := by
    rw [hn₂', wedge_eq_unit_smul_projY R t R' S']
  rcases eq_or_ne n₁ 0 with rfl | hn₁
  · set u₂ : Rˣ := h2.unit
    refine ⟨0, 0, r, s, ((u₂⁻¹ : Rˣ) : R) * ((t ^ (2 * R' * S') : Rˣ) : R), ∅, fun _ ↦ 0,
      by simp, ?_⟩
    have hx0 : projX R t (0 * a + 0 * (p : ℤ)) (0 * b + 0 * q) =
        (2 : R) • (1 : GL2SolidTorusSkein R) := by
      simp only [zero_mul, add_zero, projX_def, GL2SolidTorusSkein.proj_curve_zero_left,
        neg_zero, zpow_zero, Units.val_one, ← add_smul, one_add_one_eq_two]
    have hu₂ : ((u₂⁻¹ : Rˣ) : R) * (2 : R) = 1 := by
      change ((h2.unit⁻¹ : Rˣ) : R) * ((h2.unit : Rˣ) : R) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [Finset.sum_empty, add_zero, hx0, GL2SolidTorusSkein.core_zero, one_mul, hwedge,
      smul_mul_assoc, one_mul, lensTmul_smul_right, lensTmul_smul_left, smul_smul,
      Units.smul_def, lensTmul_smul_left]
    congr 1
    calc
      ((t ^ (2 * R' * S') : Rˣ) : R)
          = 1 * ((t ^ (2 * R' * S') : Rˣ) : R) := (one_mul _).symm
      _ = (((u₂⁻¹ : Rˣ) : R) * (2 : R)) * ((t ^ (2 * R' * S') : Rˣ) : R) := by rw [hu₂]
      _ = ((u₂⁻¹ : Rˣ) : R) * ((t ^ (2 * R' * S') : Rˣ) : R) * (2 : R) := by ring
  · obtain ⟨m, k, hn₁eq⟩ := gluing_coprime_linear_comb a (p : ℤ) b q hdet n₁
    set M : ℤ := m * a + k * (p : ℤ)
    set N : ℤ := m * b + k * q
    obtain ⟨u, rem, hrem, hcore⟩ := core_eq_scaled_projX_add_lower R t hn₁ N
    have hremW : GL2SolidTorusSkein.wedge R n₂ * rem ∈ coreDegreeLt R n₁.natAbs :=
      wedge_mul_mem_coreDegreeLt R n₂ hrem
    obtain ⟨S, coeff, hS, hsum⟩ := (mem_coreDegreeLt_iff_exists_finset R).mp hremW
    refine ⟨m, k, r, s, ((u * t ^ (2 * R' * S') : Rˣ) : R), S, coeff, ?_, ?_⟩
    · intro idx hidx
      exact abs_lt.mp (by simpa [Int.natCast_natAbs] using hS idx hidx)
    · have hprod : GL2SolidTorusSkein.core R n₁ * GL2SolidTorusSkein.wedge R n₂ =
          ((u * t ^ (2 * R' * S') : Rˣ) : R) • (projX R t M N * projY R t R' S') +
            GL2SolidTorusSkein.wedge R n₂ * rem := by
        rw [hcore, add_mul, mul_comm rem, hwedge, ← hn₁eq]
        congr 1
        rw [Units.smul_def, Units.smul_def, Units.val_mul, smul_mul_assoc, mul_smul_comm,
          smul_smul]
      rw [hprod, lensTmul_add_left, lensTmul_smul_left, ← lensTmul_smul_right, hsum,
        lensTmul_sum_left]
      congr 1
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [lensTmul_smul_left]

/-- Specialization of `lemma_lexpression` over $\mathbb{C}(t) = \mathrm{RatFunc}\,\mathbb{C}$. -/
theorem lemma_lexpression_ratFunc (p : ℕ) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) (n₁ n₂ : ℤ) :
    ∃ (m k r s : ℤ) (c : RatFunc ℂ) (S : Finset (ℤ × ℤ)) (coeff : ℤ × ℤ → RatFunc ℂ),
      (∀ idx ∈ S, -|n₁| < idx.1 ∧ idx.1 < |n₁|) ∧
      lensTmul (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet
          (GL2SolidTorusSkein.core (RatFunc ℂ) n₁ *
            GL2SolidTorusSkein.wedge (RatFunc ℂ) n₂) 1 =
        lensTmul (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet
          (projX (RatFunc ℂ) ratFuncT (m * a + k * (p : ℤ)) (m * b + k * q) *
            projY (RatFunc ℂ) ratFuncT (r * a + (p : ℤ) * s) (r * b + q * s)) (c • 1) +
        ∑ idx ∈ S, coeff idx •
          lensTmul (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet
            (GL2SolidTorusSkein.core (RatFunc ℂ) idx.1 *
              GL2SolidTorusSkein.wedge (RatFunc ℂ) idx.2) 1 :=
  lemma_lexpression (RatFunc ℂ) ratFuncT (isUnit_iff_ne_zero.mpr two_ne_zero) p a b q hdet n₁ n₂

end LExpression

/-! ### 4. Spanning Set Theorem, Cardinality Bound, and $L(5, 2)$ Witness -/

section SpanningTheorem

variable (R : Type*) [CommRing R] (t : Rˣ)

/-- Every basis tensor $(n_1) * \wedge^{(n_2)} \otimes 1$ ($n_1, n_2 \in \mathbb{Z}$) lies in the
bounded spanning submodule $\tilde{V}$ over any commutative ring $R$ with $t \in R^\times$. -/
theorem core_mul_wedge_mem_spanTildeV {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) (n₁ n₂ : ℤ) :
    lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
      (GL2SolidTorusSkein.core R n₁ * GL2SolidTorusSkein.wedge R n₂) 1 ∈
      spanTildeV R t (gluingMatrix a (p : ℤ) b q) hdet p := by
  have hmain : ∀ (d : ℕ) (i j : ℤ), i.natAbs = d →
      lensTmul R t (gluingMatrix a (p : ℤ) b q) hdet
        (GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j) 1 ∈
        spanTildeV R t (gluingMatrix a (p : ℤ) b q) hdet p := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hid
      rcases eq_or_ne i 0 with rfl | hi
      · exact core_mul_wedge_mem_spanTildeV_of_abs_le R t hp a b q hdet (by positivity) j
      · obtain ⟨m, k, hieq⟩ := gluing_coprime_linear_comb a (p : ℤ) b q hdet i
        obtain ⟨r, s, hjeq⟩ := gluing_coprime_linear_comb a (p : ℤ) b q hdet j
        have hi' : i = a * m + k * (p : ℤ) := by linarith
        have hj' : j = a * r + (p : ℤ) * s := by linarith
        obtain ⟨u, rem, hrem, hcore⟩ := core_eq_scaled_projX_add_lower R t hi (b * m + k * q)
        have hprod : GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j =
            (u * t ^ (2 * j * (b * r + q * s)) : Rˣ) •
              (projX R t (a * m + k * (p : ℤ)) (b * m + k * q) *
                projY R t (a * r + (p : ℤ) * s) (b * r + q * s)) +
              GL2SolidTorusSkein.wedge R j * rem := by
          rw [hcore, add_mul, mul_comm rem, wedge_eq_unit_smul_projY R t j (b * r + q * s)]
          rw [← hi', ← hj']
          congr 1
          rw [Units.smul_def, Units.smul_def, Units.smul_def, Units.val_mul, smul_mul_assoc,
            mul_smul_comm, smul_smul]
        rw [hprod, lensTmul_add_left, lensTmul_units_smul_left]
        refine Submodule.add_mem _ ?_ ?_
        · exact units_smul_mem R t _ (main_lemma R t hp a b q hdet m k r s)
        · refine lensTmul_one_mem_of_coreDegreeLt R t (fun i' j' hi'lt ↦ ?_)
            (wedge_mul_mem_coreDegreeLt R j hrem)
          have hlt : i'.natAbs < d := by
            rw [← Int.natCast_natAbs, hid] at hi'lt
            exact Int.ofNat_lt.mp hi'lt
          exact ih i'.natAbs hlt i' j' rfl
  exact hmain n₁.natAbs n₁ n₂ rfl

/-- Reduction from symmetrically bounded cores to nonnegative cores: $\tilde{V} \le V$. -/
theorem spanTildeV_le_spanV {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) :
    spanTildeV R t (gluingMatrix a (p : ℤ) b q) hdet p ≤
      spanV R t (gluingMatrix a (p : ℤ) b q) hdet p := by
  rw [spanTildeV_def, Submodule.span_le]
  rintro _ ⟨i, j, hi₁, hi₂, _, _, rfl⟩
  exact core_mul_wedge_mem_of_nonneg_bounds R t hp a b q hdet
    (fun n m hn0 hnle hm₁ hm₂ ↦
      mem_spanV_of_bounds R t (gluingMatrix a (p : ℤ) b q) hdet hn0 hnle hm₁ hm₂)
    i.natAbs i j rfl (abs_le.mpr ⟨hi₁, hi₂⟩)

/-- Spanning set theorem over any commutative ring $R$ with $t \in R^\times$: the elements
$(n) * \wedge^{(m)} \otimes 1$ with $0 \le n \le \lfloor p / 2 \rfloor$ and
$-\lfloor p / 2 \rfloor \le m \le \lfloor p / 2 \rfloor$ span `GL2LensSkein`. -/
theorem lens_skein_span_eq_top {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) :
    spanV R t (gluingMatrix a (p : ℤ) b q) hdet p = ⊤ := by
  rw [eq_top_iff, ← span_core_wedge_tmul_one_eq_top R t (gluingMatrix a (p : ℤ) b q) hdet,
    Submodule.span_le]
  rintro _ ⟨n₁, n₂, rfl⟩
  exact spanTildeV_le_spanV R t hp a b q hdet
    (core_mul_wedge_mem_spanTildeV R t hp a b q hdet n₁ n₂)

/-- Spanning set theorem over $\mathbb{C}(t) = \mathrm{RatFunc}\,\mathbb{C}$:
$G_t(L(p, q))$ is spanned as a $\mathbb{C}(t)$-vector space by
$\{(n) * \wedge^{(m)} \otimes 1 \mid 0 \le n \le \lfloor p/2 \rfloor,\;
-\lfloor p/2 \rfloor \le m \le \lfloor p/2 \rfloor\}$. -/
theorem lens_skein_span_eq_top_ratFunc {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) :
    spanV (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet p = ⊤ :=
  lens_skein_span_eq_top (RatFunc ℂ) ratFuncT hp a b q hdet

/-- Explicit finite spanning set of `GL2LensSkein R t γ hdet` consisting of
$(n) * \wedge^{(m)} \otimes 1$ for $n \in \{0, \dots, \lfloor p / 2 \rfloor\}$ and
$m \in \{-\lfloor p / 2 \rfloor, \dots, \lfloor p / 2 \rfloor\}$. -/
noncomputable def lensSpanningFinset (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) (p : ℕ) :
    Finset (GL2LensSkein R t γ hdet) := by
  classical
  exact ((Finset.Icc (0 : ℤ) ((p / 2 : ℕ) : ℤ)) ×ˢ
      (Finset.Icc (-((p / 2 : ℕ) : ℤ)) ((p / 2 : ℕ) : ℤ))).image
    fun nm ↦ lensTmul R t γ hdet
      (GL2SolidTorusSkein.core R nm.1 * GL2SolidTorusSkein.wedge R nm.2) 1

/-- Membership characterization for `lensSpanningFinset`. -/
@[simp]
theorem mem_lensSpanningFinset_iff (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) (p : ℕ)
    (z : GL2LensSkein R t γ hdet) :
    z ∈ lensSpanningFinset R t γ hdet p ↔
      ∃ n m : ℤ,
        0 ≤ n ∧ n ≤ ((p / 2 : ℕ) : ℤ) ∧
        -((p / 2 : ℕ) : ℤ) ≤ m ∧ m ≤ ((p / 2 : ℕ) : ℤ) ∧
        z = lensTmul R t γ hdet
          (GL2SolidTorusSkein.core R n * GL2SolidTorusSkein.wedge R m) 1 := by
  classical
  change z ∈ (((Finset.Icc (0 : ℤ) ((p / 2 : ℕ) : ℤ)) ×ˢ
      (Finset.Icc (-((p / 2 : ℕ) : ℤ)) ((p / 2 : ℕ) : ℤ))).image _) ↔ _
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨n, m, ⟨⟨hn₁, hn₂⟩, ⟨hm₁, hm₂⟩⟩, rfl⟩
    exact ⟨n, m, hn₁, hn₂, hm₁, hm₂, rfl⟩
  · rintro ⟨n, m, hn₁, hn₂, hm₁, hm₂, rfl⟩
    exact ⟨n, m, ⟨⟨hn₁, hn₂⟩, ⟨hm₁, hm₂⟩⟩, rfl⟩

/-- The `R`-span of `lensSpanningFinset` coincides with `spanV`. -/
theorem span_lensSpanningFinset_eq_spanV (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (p : ℕ) :
    Submodule.span R (lensSpanningFinset R t γ hdet p : Set (GL2LensSkein R t γ hdet)) =
      spanV R t γ hdet p := by
  rw [spanV_def]
  congr 1
  ext z
  exact mem_lensSpanningFinset_iff R t γ hdet p z

/-- The finite set `lensSpanningFinset` spans `GL2LensSkein` over any commutative ring `R`. -/
theorem span_lensSpanningFinset_eq_top {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) :
    Submodule.span R
        (lensSpanningFinset R t (gluingMatrix a (p : ℤ) b q) hdet p :
          Set (GL2LensSkein R t (gluingMatrix a (p : ℤ) b q) hdet)) = ⊤ := by
  rw [span_lensSpanningFinset_eq_spanV]
  exact lens_skein_span_eq_top R t hp a b q hdet

/-- Cardinality upper bound on the finite spanning set:
$|\text{lensSpanningFinset}| \le (\lfloor p / 2 \rfloor + 1)(2 \lfloor p / 2 \rfloor + 1)$. -/
theorem card_lensSpanningFinset_le (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) (p : ℕ) :
    (lensSpanningFinset R t γ hdet p).card ≤ (p / 2 + 1) * (2 * (p / 2) + 1) := by
  classical
  change ((((Finset.Icc (0 : ℤ) ((p / 2 : ℕ) : ℤ)) ×ˢ
      (Finset.Icc (-((p / 2 : ℕ) : ℤ)) ((p / 2 : ℕ) : ℤ))).image _).card) ≤ _
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : (((p / 2 : ℕ) : ℤ) + 1 - 0).toNat = p / 2 + 1 := by omega
  have h2 : (((p / 2 : ℕ) : ℤ) + 1 - -((p / 2 : ℕ) : ℤ)).toNat = 2 * (p / 2) + 1 := by omega
  rw [h1, h2]

/-- The $\mathfrak{gl}_2$-skein module of a lens space $L(p, q)$ is finite-dimensional over
$\mathbb{C}(t) = \mathrm{RatFunc}\,\mathbb{C}$. -/
theorem lens_skein_finite_ratFunc {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) :
    Module.Finite (RatFunc ℂ)
      (GL2LensSkein (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet) :=
  Module.finite_def.mpr
    ⟨lensSpanningFinset (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet p,
      span_lensSpanningFinset_eq_top (RatFunc ℂ) ratFuncT hp a b q hdet⟩

/-- Dimension upper bound for the $\mathfrak{gl}_2$-skein module of a lens space $L(p, q)$
over $\mathbb{C}(t) = \mathrm{RatFunc}\,\mathbb{C}$:
$\dim_{\mathbb{C}(t)} G_t(L(p, q)) \le (\lfloor p / 2 \rfloor + 1)(2 \lfloor p / 2 \rfloor + 1)$.
-/
theorem lens_skein_finrank_le_ratFunc {p : ℕ} (hp : 0 < p) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) :
    Module.finrank (RatFunc ℂ)
        (GL2LensSkein (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet) ≤
      (p / 2 + 1) * (2 * (p / 2) + 1) := by
  let S : Finset (GL2LensSkein (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet) :=
    lensSpanningFinset (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet p
  have hspan : Submodule.span (RatFunc ℂ)
      (S : Set (GL2LensSkein (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet)) = ⊤ :=
    span_lensSpanningFinset_eq_top (RatFunc ℂ) ratFuncT hp a b q hdet
  have hrange : Set.range (Subtype.val : S →
      GL2LensSkein (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet) =
      (S : Set (GL2LensSkein (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet)) :=
    Subtype.range_coe
  have hle : Module.finrank (RatFunc ℂ)
      (GL2LensSkein (RatFunc ℂ) ratFuncT (gluingMatrix a (p : ℤ) b q) hdet) ≤ S.card :=
    (finrank_le_of_span_eq_top (R := RatFunc ℂ) (hrange.symm ▸ hspan)).trans_eq
      (Fintype.card_coe S)
  exact hle.trans (card_lensSpanningFinset_le (RatFunc ℂ) ratFuncT _ hdet p)

end SpanningTheorem

/-! ### 5. Concrete Intended-Domain Witness: Lens Space $L(5, 2)$ over $\mathbb{C}(t)$ -/

section ConcreteWitness

/-- Determinant verification for the orientation-reversing gluing matrix
$\begin{pmatrix} 2 & 5 \\ 1 & 2 \end{pmatrix}$ of the lens space $L(5, 2)$. -/
theorem lens_5_2_gluing_det : (gluingMatrix 2 (5 : ℕ) 1 2).det = -1 := by
  rw [gluingMatrix_det]
  norm_num

/-- Concrete dimension upper bound for $L(5, 2)$ over $\mathbb{C}(t)$:
$\dim_{\mathbb{C}(t)} G_t(L(5, 2)) \le (\lfloor 5 / 2 \rfloor + 1)(2 \lfloor 5 / 2 \rfloor + 1)
= 15$. -/
theorem lens_5_2_finrank_le :
    Module.finrank (RatFunc ℂ)
      (GL2LensSkein (RatFunc ℂ) ratFuncT (gluingMatrix 2 (5 : ℕ) 1 2) lens_5_2_gluing_det) ≤
      15 := by
  simpa using lens_skein_finrank_le_ratFunc (p := 5) (by norm_num) 2 1 2 lens_5_2_gluing_det

/-- Concrete genus-one Heegaard splitting and Dehn-filling instantiation of `gluingMatrix 2 5 1 2`
on `TauCeti.LensSpace 5 ℓ` representing the lens space $L(5, 2)$. -/
theorem lens_5_2_dehnFilling :
    ∃ (ℓ : Fin 2 → (ZMod 5)ˣ) (hℓ : (ℓ 1 : ZMod 5) = -(2 : ZMod 5) * ℓ 0)
      (hst : (1 : ℤ) * (5 : ℤ) + (-2 : ℤ) * 2 = 1),
      (∀ x₁ x₂ : Circle,
        (TauCeti.unknotLensSpaceDehnFilling 5 ℓ hst hℓ).gluing (x₁, x₂) =
          (x₁ ^ (5 : ℤ) * x₂ ^ (2 : ℤ), x₁ ^ (2 : ℤ) * x₂ ^ (1 : ℤ))) ∧
      Set.range (TauCeti.unknotLensSpaceDehnFilling 5 ℓ hst hℓ).solidTorusEmbedding =
        (TauCeti.LensSpace.heegaardSplitting 5 ℓ).left ∧
      Set.range (TauCeti.unknotLensSpaceDehnFilling 5 ℓ hst hℓ).exteriorEmbedding =
        (TauCeti.LensSpace.heegaardSplitting 5 ℓ).right ∧
      (TauCeti.LensSpace.heegaardSplitting 5 ℓ).genus = 1 := by
  let u3 : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩
  let ℓ : Fin 2 → (ZMod 5)ˣ := fun i ↦ if i = 0 then 1 else u3
  have hℓ : (ℓ 1 : ZMod 5) = -(2 : ZMod 5) * ℓ 0 := by decide
  obtain ⟨hst, hgluing, hleft, hright, hgenus⟩ :=
    lensSpace_dehnFilling_of_gluingMatrix 5 2 1 2 lens_5_2_gluing_det ℓ hℓ
  exact ⟨ℓ, hℓ, hst, hgluing, hleft, hright, hgenus⟩

end ConcreteWitness

end Papers.arxiv_2110_14618
