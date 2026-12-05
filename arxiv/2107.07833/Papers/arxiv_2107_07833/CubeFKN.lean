module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07833.Rounding
public import PaperLib.Analysis.BooleanFunction.Junta
public import PaperLib.Analysis.BooleanFunction.SpectralDecomposition

/-!
# $\{0, 1\}$-Hypercube Coordinates and Friedgut–Kalai–Naor Stability

$\{0, 1\}$-coordinate Walsh–Fourier bridges and the $L_2$, $L_0$, and $L_\infty$
Friedgut–Kalai–Naor stability theorems and sharpness witnesses on the Boolean hypercube
$(\iota \to \mathrm{Bool}) \to \mathbb{R}$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.cubeCoord01`, `Papers.arxiv_2107_07833.IsCubeDictatorOrConst01`,
  `Papers.arxiv_2107_07833.isSignedDictatorOrConst_one_sub_two_mul_iff`,
  `Papers.arxiv_2107_07833.hasFourierDegreeLE_one_cubeAffine01`,
  `Papers.arxiv_2107_07833.fourierCoeff_singleton_cubeAffine01`: $\{0, 1\}$-coordinate
  functions, $\{0, 1\}$ dictators and constants, and affine Walsh–Fourier formulas.
- `Papers.arxiv_2107_07833.fkn_cube_zero_one`,
  `Papers.arxiv_2107_07833.fkn_cube_linear_close_to_boolean`,
  `Papers.arxiv_2107_07833.cubeProb`, `Papers.arxiv_2107_07833.fkn_cube_l0`,
  `Papers.arxiv_2107_07833.fkn_cube_linf`,
  `Papers.arxiv_2107_07833.exists_cube_l0_linf_counterexample_quarter`: $\{0, 1\}$-valued
  $L_2$, $L_0$, and $L_\infty$ Friedgut–Kalai–Naor theorems and sharpness witnesses at threshold
  $1 / 4$.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 1 Notation (`\Pr`): `Papers.arxiv_2107_07833.cubeProb`.
  - `\label{thm:FKN}`: `Papers.arxiv_2107_07833.cubeCoord01`,
    `Papers.arxiv_2107_07833.IsCubeDictatorOrConst01`,
    `Papers.arxiv_2107_07833.fkn_cube_zero_one`.
  - `\label{cor:FKN}`: `Papers.arxiv_2107_07833.fkn_cube_linear_close_to_boolean`.
  - `\label{lem:L0-FKN}`: `Papers.arxiv_2107_07833.fkn_cube_l0`.
  - `\label{lem:Linf-FKN}`: `Papers.arxiv_2107_07833.fkn_cube_linf`,
    `Papers.arxiv_2107_07833.exists_cube_l0_linf_counterexample_quarter`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open scoped BigOperators BooleanFunction
open BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true)

/-! ### $\{0, 1\}$-Hypercube Coordinates, Dictators, and Affine Walsh–Fourier Identities -/

section CubeCoordAndDictators
variable {ι : Type*}

/-- The $i$-th $\{0, 1\}$-coordinate function $x_i := \mathbf{1}_{x(i) = \mathrm{true}}$ on
$\iota \to \mathrm{Bool}$. -/
def cubeCoord01 (i : ι) (x : ι → Bool) : ℝ := if x i then 1 else 0
/-- Definitional unfolding of `cubeCoord01`. -/
theorem cubeCoord01_def (i : ι) (x : ι → Bool) :
    cubeCoord01 i x = if x i then 1 else 0 := by rfl
@[simp, grind =] lemma cubeCoord01_const_false (i : ι) :
    cubeCoord01 i (fun _ ↦ false) = 0 := by rw [cubeCoord01_def]; simp
@[simp, grind =] lemma cubeCoord01_const_true (i : ι) :
    cubeCoord01 i (fun _ ↦ true) = 1 := by rw [cubeCoord01_def]; simp
@[simp, grind =] lemma cubeCoord01_update_self [DecidableEq ι] (i : ι) (x : ι → Bool) (b : Bool) :
    cubeCoord01 i (Function.update x i b) = if b then 1 else 0 := by rw [cubeCoord01_def]; simp
@[simp, grind =] lemma cubeCoord01_update_of_ne [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (x : ι → Bool) (b : Bool) :
    cubeCoord01 i (Function.update x j b) = cubeCoord01 i x := by
  rw [cubeCoord01_def, cubeCoord01_def]; simp [hij]
/-- Affine bridge $x_i = (1 - \sigma(x_i)) / 2$ between $\{0, 1\}$-coordinates and $\pm 1$
signs. -/
theorem cubeCoord01_eq_one_sub_boolSign_div_two (i : ι) (x : ι → Bool) :
    cubeCoord01 i x = (1 - boolSign (x i)) / 2 := by
  rw [cubeCoord01_def]; cases x i <;> simp [boolSign_false, boolSign_true]
/-- Inverse affine bridge $1 - 2 x_i = \sigma(x_i)$. -/
theorem one_sub_two_mul_cubeCoord01 (i : ι) (x : ι → Bool) :
    1 - 2 * cubeCoord01 i x = boolSign (x i) := by
  rw [cubeCoord01_eq_one_sub_boolSign_div_two]; ring
/-- Every coordinate function `cubeCoord01 i` takes values in $\{0, 1\}$. -/
theorem isBooleanValued_cubeCoord01 (i : ι) : IsBooleanValued (cubeCoord01 i) :=
  isBooleanValued_iff.mpr fun x ↦ by
    rw [cubeCoord01_def]; cases x i <;> [exact Or.inl rfl; exact Or.inr rfl]
/-- Predicate asserting that $g : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ is one of the
$\{0, 1\}$ constant or dictator functions $\{0, 1, x_i, 1 - x_i : i \in \iota\}$. -/
def IsCubeDictatorOrConst01 (g : (ι → Bool) → ℝ) : Prop :=
  g = 0 ∨ g = 1 ∨ ∃ i : ι, g = cubeCoord01 i ∨ g = 1 - cubeCoord01 i
/-- Definitional unfolding of `IsCubeDictatorOrConst01`. -/
theorem isCubeDictatorOrConst01_def (g : (ι → Bool) → ℝ) :
    IsCubeDictatorOrConst01 g =
      (g = 0 ∨ g = 1 ∨ ∃ i : ι, g = cubeCoord01 i ∨ g = 1 - cubeCoord01 i) := by rfl
@[simp, grind =] theorem isCubeDictatorOrConst01_iff {g : (ι → Bool) → ℝ} :
    IsCubeDictatorOrConst01 g ↔
      g = 0 ∨ g = 1 ∨ ∃ i : ι, g = cubeCoord01 i ∨ g = 1 - cubeCoord01 i := by rfl
/-- Every $\{0, 1\}$ constant or dictator function takes values in $\{0, 1\}$. -/
theorem IsCubeDictatorOrConst01.isBooleanValued {g : (ι → Bool) → ℝ}
    (hg : IsCubeDictatorOrConst01 g) : IsBooleanValued g := by
  rw [isCubeDictatorOrConst01_iff] at hg
  rcases hg with rfl | rfl | ⟨i, rfl | rfl⟩
  · exact isBooleanValued_zero
  · exact isBooleanValued_one
  · exact isBooleanValued_cubeCoord01 i
  · refine isBooleanValued_iff.mpr fun x ↦ ?_
    rcases isBooleanValued_iff.mp (isBooleanValued_cubeCoord01 i) x with h0 | h1 <;>
      [exact Or.inr (by simp [Pi.sub_apply, h0]); exact Or.inl (by simp [Pi.sub_apply, h1])]
/-- Complement closure: if $g$ is a $\{0, 1\}$ constant or dictator, so is $1 - g$. -/
theorem IsCubeDictatorOrConst01.one_sub {g : (ι → Bool) → ℝ}
    (hg : IsCubeDictatorOrConst01 g) : IsCubeDictatorOrConst01 (1 - g) := by
  rw [isCubeDictatorOrConst01_iff] at hg ⊢
  rcases hg with rfl | rfl | ⟨i, rfl | rfl⟩
  · exact Or.inr (Or.inl (sub_zero 1))
  · exact Or.inl (sub_self 1)
  · exact Or.inr (Or.inr ⟨i, Or.inr rfl⟩)
  · exact Or.inr (Or.inr ⟨i, Or.inl (sub_sub_self 1 (cubeCoord01 i))⟩)
/-- Pointwise $\{0, 1\}$ vs $\{\pm 1\}$ bridge: $1 - 2 g$ is $\{\pm 1\}$-valued iff $g$ is
$\{0, 1\}$-valued. -/
theorem isBoolValued_one_sub_two_mul_iff {g : (ι → Bool) → ℝ} :
    IsBoolValued (fun x ↦ 1 - 2 * g x) ↔ IsBooleanValued g := by
  rw [isBoolValued_iff, isBooleanValued_iff]
  exact forall_congr' fun x ↦
    ⟨by rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)],
      by rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]⟩
/-- Exact correspondence between $\{\pm 1\}$ signed dictators/constants and $\{0, 1\}$
dictators/constants under $g \mapsto 1 - 2 g$. -/
theorem isSignedDictatorOrConst_one_sub_two_mul_iff {g : (ι → Bool) → ℝ} :
    IsSignedDictatorOrConst (fun x ↦ 1 - 2 * g x) ↔ IsCubeDictatorOrConst01 g := by
  rw [isSignedDictatorOrConst_iff, isCubeDictatorOrConst01_iff]
  have hc0 : ((fun x ↦ 1 - 2 * g x) = fun _ ↦ (1 : ℝ)) ↔ g = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hc1 : ((fun x ↦ 1 - 2 * g x) = fun _ ↦ (-1 : ℝ)) ↔ g = 1 := by
    simp only [funext_iff, Pi.one_apply]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hd0 : ∀ i : ι,
      ((fun x ↦ 1 - 2 * g x) = fun x ↦ boolSign (x i)) ↔ g = cubeCoord01 i := fun i ↦ by
    simp only [funext_iff, ← one_sub_two_mul_cubeCoord01 i]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hd1 : ∀ i : ι,
      ((fun x ↦ 1 - 2 * g x) = fun x ↦ -boolSign (x i)) ↔ g = 1 - cubeCoord01 i := fun i ↦ by
    simp only [funext_iff, ← one_sub_two_mul_cubeCoord01 i, Pi.sub_apply, Pi.one_apply]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hc0, hc1, hd0, hd1]
private lemma update_congr_classical [DecidableEq ι] (x : ι → Bool) (k : ι) (b : Bool) :
    @Function.update ι (fun _ ↦ Bool) (Classical.decEq ι) x k b = Function.update x k b := by
  ext m; by_cases hm : m = k <;> [subst hm; skip] <;> simp [*]
private lemma dependsOnlyOn_of_forall_update_eq [Finite ι] [DecidableEq ι] {J : Finset ι}
    {g : (ι → Bool) → ℝ}
    (h : ∀ k ∉ J, ∀ x : ι → Bool,
      g (Function.update x k true) = g (Function.update x k false)) :
    DependsOnlyOn J g := by
  cases nonempty_fintype ι; rw [dependsOnlyOn_iff]
  suffices ∀ (s : Finset ι) (x y : ι → Bool),
      (∀ i ∈ J, x i = y i) → (∀ k, x k ≠ y k → k ∈ s) → g x = g y from
    fun x y hJ ↦ this Finset.univ x y hJ fun k _ ↦ Finset.mem_univ k
  intro s; induction s using Finset.induction with
  | empty =>
    exact fun x y _ hs ↦
      congr_arg g (funext fun k ↦ by by_contra hne; exact Finset.notMem_empty k (hs k hne))
  | insert k s hks ih =>
    intro x y hJ hs
    by_cases hxk : x k = y k
    · exact ih x y hJ fun m hm ↦
        (Finset.mem_insert.mp (hs m hm)).resolve_left fun hmk ↦ hm (hmk ▸ hxk)
    · have hkJ : k ∉ J := fun hm ↦ hxk (hJ k hm)
      let x' := Function.update x k (y k)
      have hgx : g x = g x' := by
        cases h1 : x k <;> cases h2 : y k
        · exact absurd (h1.trans h2.symm) hxk
        · calc g x = g (Function.update x k false) := by
                rw [Function.update_eq_self_iff.mpr h1.symm]
            _ = g (Function.update x k true) := (h k hkJ x).symm
            _ = g x' := by simp [x', h2]
        · calc g x = g (Function.update x k true) := by
                rw [Function.update_eq_self_iff.mpr h1.symm]
            _ = g (Function.update x k false) := h k hkJ x
            _ = g x' := by simp [x', h2]
        · exact absurd (h1.trans h2.symm) hxk
      refine hgx.trans (ih x' y (fun i hi ↦ ?_) fun m hm ↦ ?_)
      · dsimp [x']; by_cases hik : i = k <;> [subst hik; skip] <;> simp [*, hJ i hi]
      · have hmk : m ≠ k := fun heq ↦ hm (by subst heq; simp [x'])
        exact (Finset.mem_insert.mp (hs m (by simpa [x', hmk] using hm))).resolve_left hmk

end CubeCoordAndDictators

section CubeAffineFourier
variable {ι : Type*} [Fintype ι]

private lemma hasFourierDegreeLE_sum {α : Type*} (d : ℕ) (s : Finset α)
    (f : α → (ι → Bool) → ℝ) (hf : ∀ a ∈ s, HasFourierDegreeLE d (f a)) :
    HasFourierDegreeLE d (fun x ↦ ∑ a ∈ s, f a x) := fun S hS ↦ by
  rw [fourierCoeff_sum]; exact Finset.sum_eq_zero fun a ha ↦ hf a ha S hS
private lemma hasFourierDegreeLE_one_cubeCoord01 (i : ι) :
    HasFourierDegreeLE 1 (cubeCoord01 i) := by
  rw [show cubeCoord01 i = fun x ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * walshChar {i} x from
    funext fun x ↦ by rw [cubeCoord01_eq_one_sub_boolSign_div_two, walshChar_singleton]; ring]
  exact (hasFourierDegreeLE_const 1 (1 / 2)).sub
    ((hasFourierDegreeLE_walshChar (d := 1) (S := {i}) (by simp)).smul (1 / 2))
/-- Every $\{0, 1\}$-coordinate affine form $c + \sum_{i \in \iota} c_i x_i$ has Walsh–Fourier
degree at most $1$. -/
theorem hasFourierDegreeLE_one_cubeAffine01 (c : ℝ) (c_vec : ι → ℝ) :
    HasFourierDegreeLE 1 (fun x ↦ c + ∑ i : ι, c_vec i * cubeCoord01 i x) :=
  (hasFourierDegreeLE_const 1 c).add
    (hasFourierDegreeLE_sum 1 Finset.univ _ fun i _ ↦
      (hasFourierDegreeLE_one_cubeCoord01 i).smul (c_vec i))
/-- Singleton Walsh–Fourier coefficient of an affine form in $\{0, 1\}$-coordinates:
$\widehat{f}(\{i\}) = -c_i / 2$ for $f(x) = c + \sum_{j \in \iota} c_j x_j$. -/
theorem fourierCoeff_singleton_cubeAffine01 (c : ℝ) (c_vec : ι → ℝ) (i : ι) :
    fourierCoeff (fun x ↦ c + ∑ j : ι, c_vec j * cubeCoord01 j x) {i} = -(c_vec i / 2) := by
  classical
  have hcoord : ∀ j : ι,
      fourierCoeff (cubeCoord01 j) {i} = if j = i then -(1 / 2 : ℝ) else 0 := fun j ↦ by
    rw [show cubeCoord01 j = fun x ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * walshChar {j} x from
      funext fun x ↦ by rw [cubeCoord01_eq_one_sub_boolSign_div_two, walshChar_singleton]; ring,
      fourierCoeff_sub, fourierCoeff_const, fourierCoeff_smul, fourierCoeff_walshChar]
    simp only [Finset.singleton_nonempty, ↓reduceIte, Finset.singleton_inj]
    split_ifs <;> ring
  rw [fourierCoeff_add, fourierCoeff_const, fourierCoeff_sum]
  simp only [Finset.singleton_nonempty, ↓reduceIte, zero_add]
  simp_rw [fourierCoeff_smul, hcoord]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp only [↓reduceIte]; ring

end CubeAffineFourier

/-! ### $L_2$, $L_0$, and $L_\infty$ Friedgut–Kalai–Naor Theorems on the $\{0, 1\}$ Cube -/

section CubeFKN
variable {ι : Type*} [Fintype ι]

/-- **Friedgut–Kalai–Naor Theorem on the $\{0, 1\}$ Hypercube**: for any finite index type $\iota$
and any $\{0, 1\}$-valued function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$, there exists a
$\{0, 1\}$ constant or dictator $g \in \{0, 1, x_i, 1 - x_i : i \in \iota\}$ such that
$\mathbb{E}[(f - g)^2] \le 600\,\mathbb{E}[(f - f^{\le 1})^2]$. -/
theorem fkn_cube_zero_one {f : (ι → Bool) → ℝ} (hf : IsBooleanValued f) :
    ∃ g : (ι → Bool) → ℝ,
      IsCubeDictatorOrConst01 g ∧
      cubeExpect (fun x ↦ (f x - g x) ^ 2) ≤
        600 * cubeExpect (fun x ↦ (f x - fourierTruncProj 1 f x) ^ 2) := by
  let F : (ι → Bool) → ℝ := fun x ↦ 1 - 2 * f x
  have hF : IsBoolValued F := isBoolValued_one_sub_two_mul_iff.mpr hf
  obtain ⟨H, hH, hL2, _⟩ := hF.exists_isSignedDictatorOrConst_approx
  let g : (ι → Bool) → ℝ := fun x ↦ (1 - H x) / 2
  have hHg : (fun x ↦ 1 - 2 * g x) = H := funext fun x ↦ by dsimp [g]; ring
  have hg : IsCubeDictatorOrConst01 g :=
    isSignedDictatorOrConst_one_sub_two_mul_iff.mp (hHg ▸ hH)
  have hdiff : cubeExpect (fun x ↦ (F x - H x) ^ 2) =
      4 * cubeExpect (fun x ↦ (f x - g x) ^ 2) := by
    rw [← cubeExpect_smul]; exact congr_arg cubeExpect (funext fun x ↦ by dsimp [F, g]; ring)
  have htail : cubeExpect (fun x ↦ (F x - fourierTruncProj 1 F x) ^ 2) =
      4 * cubeExpect (fun x ↦ (f x - fourierTruncProj 1 f x) ^ 2) := by
    rw [cubeExpect_sub_fourierTruncProj_sq, cubeExpect_sub_fourierTruncProj_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hne : S.Nonempty :=
      Finset.card_pos.mp (Nat.zero_lt_one.trans (Finset.mem_filter.mp hS).2)
    have hFS : fourierCoeff F S = -(2 * fourierCoeff f S) := by
      change fourierCoeff (fun x ↦ (1 : ℝ) - 2 * f x) S = _
      rw [fourierCoeff_sub, fourierCoeff_const, fourierCoeff_smul]
      simp only [hne, ↓reduceIte, zero_sub]
    rw [hFS]; ring
  exact ⟨g, hg, by linarith⟩

/-- **Linear-Close-to-Boolean FKN Corollary on the $\{0, 1\}$ Hypercube**: for any affine function
$f(x) = c + \sum_{i \in \iota} c_i x_i$ on $\iota \to \mathrm{Bool}$, there exist integer
coefficients $d : \iota \to \mathbb{Z}$ taking values in $\{-1, 0, 1\}$ with at most one nonzero
entry such that $\sum_{i \in \iota} (c_i - d_i)^2 \le 4808\,\mathbb{E}[\mathrm{dist}(f(x),
\{0, 1\})^2]$. -/
theorem fkn_cube_linear_close_to_boolean (c : ℝ) (cVec : ι → ℝ) :
    ∃ d : ι → ℤ,
      (∀ i : ι, d i = -1 ∨ d i = 0 ∨ d i = 1) ∧
      (Finset.univ.filter fun i : ι ↦ d i ≠ 0).card ≤ 1 ∧
      ∑ i : ι, (cVec i - (d i : ℝ)) ^ 2 ≤
        4808 *
          cubeExpect (fun x ↦ distZeroOne (c + ∑ i : ι, cVec i * cubeCoord01 i x) ^ 2) := by
  classical
  let f : (ι → Bool) → ℝ := fun x ↦ c + ∑ i : ι, cVec i * cubeCoord01 i x
  let F : (ι → Bool) → ℝ := fun x ↦ roundZeroOne (f x)
  let ε : ℝ := cubeExpect (fun x ↦ distZeroOne (f x) ^ 2)
  have hfF : cubeExpect (fun x ↦ (f x - F x) ^ 2) = ε :=
    congr_arg cubeExpect (funext fun x ↦ sub_roundZeroOne_sq (f x))
  have htail : cubeExpect (fun x ↦ (F x - fourierTruncProj 1 F x) ^ 2) ≤ ε := by
    rw [cubeExpect_sub_fourierTruncProj_sq]
    have hdeg := hasFourierDegreeLE_one_cubeAffine01 c cVec
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff F S ^ 2
        = ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card),
            fourierCoeff (fun x ↦ f x - F x) S ^ 2 := Finset.sum_congr rfl fun S hS ↦ by
              rw [fourierCoeff_sub, hdeg S (Finset.mem_filter.mp hS).2, zero_sub, neg_sq]
      _ ≤ ∑ S : Finset ι, fourierCoeff (fun x ↦ f x - F x) S ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ε := (parseval _).symm.trans hfF
  obtain ⟨g, hg, hgL2⟩ := fkn_cube_zero_one (isBooleanValued_comp_roundZeroOne f)
  have hfg : cubeExpect (fun x ↦ (f x - g x) ^ 2) ≤ 1202 * ε := by
    have hmon := cubeExpect_mono fun x ↦
      show (f x - g x) ^ 2 ≤ 2 * (f x - F x) ^ 2 + 2 * (F x - g x) ^ 2 by
        nlinarith [sq_nonneg ((f x - F x) - (F x - g x))]
    rw [cubeExpect_add, cubeExpect_smul, cubeExpect_smul, hfF] at hmon; linarith
  have hsingle (i₀ : ι) (s : ℤ) (hs : s = -1 ∨ s = 1) :
      (∀ i : ι, (if i = i₀ then s else 0) = -1 ∨
        (if i = i₀ then s else 0) = 0 ∨ (if i = i₀ then s else 0) = 1) ∧
      (Finset.univ.filter fun i : ι ↦ (if i = i₀ then s else 0) ≠ 0).card ≤ 1 :=
    ⟨fun i ↦ by split_ifs <;> [exact hs.imp id Or.inr; exact Or.inr (Or.inl rfl)],
      Finset.card_le_one.mpr fun i hi j hj ↦ by
        have hi' : i = i₀ := by by_contra hne; simp [hne] at hi
        have hj' : j = i₀ := by by_contra hne; simp [hne] at hj
        exact hi'.trans hj'.symm⟩
  have hrep : ∃ (d₀ : ℝ) (d : ι → ℤ),
      (∀ i : ι, d i = -1 ∨ d i = 0 ∨ d i = 1) ∧
      (Finset.univ.filter fun i : ι ↦ d i ≠ 0).card ≤ 1 ∧
      g = fun x ↦ d₀ + ∑ i : ι, (d i : ℝ) * cubeCoord01 i x := by
    rw [isCubeDictatorOrConst01_iff] at hg
    rcases hg with rfl | rfl | ⟨i₀, rfl | rfl⟩
    · exact ⟨0, fun _ ↦ 0, fun _ ↦ Or.inr (Or.inl rfl), by simp, funext fun _ ↦ by simp⟩
    · exact ⟨1, fun _ ↦ 0, fun _ ↦ Or.inr (Or.inl rfl), by simp, funext fun _ ↦ by simp⟩
    · obtain ⟨hm, hc⟩ := hsingle i₀ 1 (Or.inr rfl)
      exact ⟨0, fun i ↦ if i = i₀ then 1 else 0, hm, hc, funext fun x ↦ by
        rw [zero_add, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp⟩
    · obtain ⟨hm, hc⟩ := hsingle i₀ (-1) (Or.inl rfl)
      exact ⟨1, fun i ↦ if i = i₀ then -1 else 0, hm, hc, funext fun x ↦ by
        rw [Pi.sub_apply, Pi.one_apply, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [sub_eq_add_neg]⟩
  obtain ⟨d₀, d, hd_mem, hd_card, hgeq⟩ := hrep
  refine ⟨d, hd_mem, hd_card, ?_⟩
  have hparseval : (1 / 4 : ℝ) * ∑ i : ι, (cVec i - (d i : ℝ)) ^ 2 ≤
      cubeExpect (fun x ↦ (f x - g x) ^ 2) := by
    calc (1 / 4 : ℝ) * ∑ i : ι, (cVec i - (d i : ℝ)) ^ 2
        = ∑ i : ι, fourierCoeff (fun x ↦ f x - g x) {i} ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [fourierCoeff_sub, fourierCoeff_singleton_cubeAffine01 c cVec i, hgeq,
              fourierCoeff_singleton_cubeAffine01 d₀ (fun j ↦ (d j : ℝ)) i]; ring
      _ = ∑ S ∈ (Finset.univ : Finset ι).powersetCard 1,
            fourierCoeff (fun x ↦ f x - g x) S ^ 2 := by
            rw [Finset.powersetCard_one, Finset.sum_map]; rfl
      _ ≤ ∑ S : Finset ι, fourierCoeff (fun x ↦ f x - g x) S ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = cubeExpect (fun x ↦ (f x - g x) ^ 2) := (parseval _).symm
  linarith

/-- Uniform event probability
$\Pr_{x \in \{0, 1\}^\iota}[P(x)] := \mathbb{E}_x[\mathbf{1}_{P(x)}]$ on the Boolean hypercube. -/
def cubeProb (P : (ι → Bool) → Prop) : ℝ :=
  cubeExpect (fun x ↦ by classical exact if P x then 1 else 0)
/-- Definitional unfolding of `cubeProb`. -/
theorem cubeProb_def (P : (ι → Bool) → Prop) :
    cubeProb P = cubeExpect (fun x ↦ by classical exact if P x then 1 else 0) := by rfl
@[simp, grind =] lemma cubeProb_false : cubeProb (fun _ : ι → Bool ↦ False) = 0 := by
  rw [cubeProb_def]; simp
@[simp, grind =] lemma cubeProb_true : cubeProb (fun _ : ι → Bool ↦ True) = 1 := by
  rw [cubeProb_def]; simp
/-- Uniform event probability is nonnegative. -/
theorem cubeProb_nonneg (P : (ι → Bool) → Prop) : 0 ≤ cubeProb P := by
  rw [cubeProb_def]; exact cubeExpect_nonneg fun _ ↦ by classical split_ifs <;> norm_num
/-- Uniform event probability is at most $1$. -/
theorem cubeProb_le_one (P : (ι → Bool) → Prop) : cubeProb P ≤ 1 := by
  rw [cubeProb_def]
  exact (cubeExpect_mono fun _ ↦ by classical split_ifs <;> norm_num).trans_eq
    (cubeExpect_const 1)
/-- Monotonicity of uniform event probability under pointwise implication. -/
theorem cubeProb_mono {P Q : (ι → Bool) → Prop} (h : ∀ x, P x → Q x) :
    cubeProb P ≤ cubeProb Q := by
  rw [cubeProb_def, cubeProb_def]; refine cubeExpect_mono fun x ↦ ?_
  classical by_cases hp : P x <;> [simp [hp, h x hp]; (split_ifs <;> norm_num)]

private lemma half_le_cubeProb_of_split_coord [DecidableEq ι] (i : ι) {P : (ι → Bool) → Prop}
    (h : ∀ x : ι → Bool, P (Function.update x i false) ∨ P (Function.update x i true)) :
    (1 / 2 : ℝ) ≤ cubeProb P := by
  classical
  let ind : (ι → Bool) → ℝ := fun x ↦ if P x then 1 else 0
  rw [show cubeProb P = cubeExpect ind by rw [cubeProb_def], cubeExpect_split_coord i]
  refine (cubeExpect_const (1 / 2)).symm.trans_le (cubeExpect_mono fun x ↦ ?_)
  rw [update_congr_classical, update_congr_classical]
  have hnn : ∀ y, 0 ≤ ind y := fun y ↦ by dsimp [ind]; split_ifs <;> norm_num
  rcases h x with h0 | h1
  · have hi0 : ind (Function.update x i false) = 1 := by simp [ind, h0]
    linarith [hnn (Function.update x i true)]
  · have hi1 : ind (Function.update x i true) = 1 := by simp [ind, h1]
    linarith [hnn (Function.update x i false)]

private lemma quarter_le_cubeProb_of_split_two_coords [DecidableEq ι] {i j : ι}
    {P : (ι → Bool) → Prop}
    (h : ∀ x : ι → Bool,
      P (Function.update (Function.update x j false) i false) ∨
      P (Function.update (Function.update x j false) i true) ∨
      P (Function.update (Function.update x j true) i false) ∨
      P (Function.update (Function.update x j true) i true)) :
    (1 / 4 : ℝ) ≤ cubeProb P := by
  classical
  let ind : (ι → Bool) → ℝ := fun x ↦ if P x then 1 else 0
  let g₁ : (ι → Bool) → ℝ := fun x ↦
    (ind (Function.update x i false) + ind (Function.update x i true)) / 2
  rw [show cubeProb P = cubeExpect ind by rw [cubeProb_def], cubeExpect_split_coord i,
    show (fun x ↦ (ind (@Function.update ι _ (Classical.decEq ι) x i false) +
      ind (@Function.update ι _ (Classical.decEq ι) x i true)) / 2) = g₁ from
      funext fun x ↦ by rw [update_congr_classical, update_congr_classical],
    cubeExpect_split_coord j]
  refine (cubeExpect_const (1 / 4)).symm.trans_le (cubeExpect_mono fun x ↦ ?_)
  rw [update_congr_classical, update_congr_classical]; dsimp [g₁]
  have hnn : ∀ y, 0 ≤ ind y := fun y ↦ by dsimp [ind]; split_ifs <;> norm_num
  have hind : ∀ y, P y → ind y = 1 := fun y hy ↦ by simp [ind, hy]
  have h00 := hnn (Function.update (Function.update x j false) i false)
  have h10 := hnn (Function.update (Function.update x j false) i true)
  have h01 := hnn (Function.update (Function.update x j true) i false)
  have h11 := hnn (Function.update (Function.update x j true) i true)
  rcases h x with hp | hp | hp | hp <;> linarith [hind _ hp]

private lemma cubeAffine01_update_true_sub_false [DecidableEq ι] (c : ℝ) (cVec : ι → ℝ)
    (i : ι) (x : ι → Bool) :
    (c + ∑ k : ι, cVec k * cubeCoord01 k (Function.update x i true)) -
      (c + ∑ k : ι, cVec k * cubeCoord01 k (Function.update x i false)) = cVec i := by
  have hdiff : (∑ k : ι, cVec k * cubeCoord01 k (Function.update x i true)) -
      (∑ k : ι, cVec k * cubeCoord01 k (Function.update x i false)) = cVec i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [cubeCoord01_update_of_ne hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  linarith

/-- **$L_0$ Friedgut–Kalai–Naor Lemma on the $\{0, 1\}$ Hypercube**: if an affine function
$f(x) = c + \sum_{i \in \iota} c_i x_i$ satisfies $\Pr_x[f(x) \notin \{0, 1\}] < 1 / 4$, then $f$
itself is one of the $\{0, 1\}$ constants or dictators $\{0, 1, x_i, 1 - x_i : i \in \iota\}$; in
particular, every $c_i \in \{-1, 0, 1\}$ and at most one $c_i$ is nonzero. -/
theorem fkn_cube_l0 (c : ℝ) (cVec : ι → ℝ)
    (hprob : cubeProb (fun x ↦
      (c + ∑ i : ι, cVec i * cubeCoord01 i x) ≠ 0 ∧
      (c + ∑ i : ι, cVec i * cubeCoord01 i x) ≠ 1) < 1 / 4) :
    IsCubeDictatorOrConst01 (fun x ↦ c + ∑ i : ι, cVec i * cubeCoord01 i x) ∧
      (∀ i : ι, cVec i = -1 ∨ cVec i = 0 ∨ cVec i = 1) ∧
      (Finset.univ.filter fun i : ι ↦ cVec i ≠ 0).card ≤ 1 := by
  classical
  let f : (ι → Bool) → ℝ := fun x ↦ c + ∑ i : ι, cVec i * cubeCoord01 i x
  let Bad : (ι → Bool) → Prop := fun x ↦ f x ≠ 0 ∧ f x ≠ 1
  change cubeProb Bad < 1 / 4 at hprob
  have not_bad_iff : ∀ x, ¬ Bad x ↔ f x = 0 ∨ f x = 1 := fun x ↦ by dsimp [Bad]; tauto
  have hc_mem : ∀ i : ι, cVec i = -1 ∨ cVec i = 0 ∨ cVec i = 1 := fun i ↦ by
    by_contra hnot; push Not at hnot; obtain ⟨hm1, h0, h1⟩ := hnot
    have hhalf : (1 / 2 : ℝ) ≤ cubeProb Bad :=
      half_le_cubeProb_of_split_coord i fun x ↦ by
        by_contra hboth; push Not at hboth; obtain ⟨hb0, hb1⟩ := hboth
        have hdiff : f (Function.update x i true) - f (Function.update x i false) = cVec i :=
          cubeAffine01_update_true_sub_false c cVec i x
        rcases (not_bad_iff _).mp hb0 with hu0 | hu0 <;>
          rcases (not_bad_iff _).mp hb1 with hu1 | hu1 <;>
          [exact h0 (by linarith); exact h1 (by linarith);
            exact hm1 (by linarith); exact h0 (by linarith)]
    linarith
  have hcard : (Finset.univ.filter fun i : ι ↦ cVec i ≠ 0).card ≤ 1 := by
    rw [Finset.card_le_one]; intro i hi j hj; by_contra hij
    have hji : j ≠ i := Ne.symm hij
    have hci : cVec i = -1 ∨ cVec i = 1 := (hc_mem i).elim Or.inl
      fun h ↦ h.elim (fun h0 ↦ absurd h0 (Finset.mem_filter.mp hi).2) Or.inr
    have hcj : cVec j = -1 ∨ cVec j = 1 := (hc_mem j).elim Or.inl
      fun h ↦ h.elim (fun h0 ↦ absurd h0 (Finset.mem_filter.mp hj).2) Or.inr
    have hqtr : (1 / 4 : ℝ) ≤ cubeProb Bad :=
      quarter_le_cubeProb_of_split_two_coords (i := i) (j := j) fun x ↦ by
        by_contra hall; push Not at hall; obtain ⟨h00, h10, h01, h11⟩ := hall
        let x00 := Function.update (Function.update x j false) i false
        let x10 := Function.update (Function.update x j false) i true
        let x01 := Function.update (Function.update x j true) i false
        let x11 := Function.update (Function.update x j true) i true
        have hd_i0 : f x10 - f x00 = cVec i :=
          cubeAffine01_update_true_sub_false c cVec i (Function.update x j false)
        have hd_i1 : f x11 - f x01 = cVec i :=
          cubeAffine01_update_true_sub_false c cVec i (Function.update x j true)
        have hd_j : f x01 - f x00 = cVec j := by
          change f (Function.update (Function.update x j true) i false) -
            f (Function.update (Function.update x j false) i false) = cVec j
          rw [Function.update_comm hji true false x, Function.update_comm hji false false x]
          exact cubeAffine01_update_true_sub_false c cVec j (Function.update x i false)
        have nb : ∀ {y}, ¬ Bad y → f y = 0 ∨ f y = 1 := fun hy ↦ (not_bad_iff _).mp hy
        rcases hci with hi_val | hi_val <;> rcases hcj with hj_val | hj_val
        · rcases nb h00 with _ | _ <;> rcases nb h11 with _ | _ <;> linarith
        · rcases nb h10 with _ | _ <;> rcases nb h01 with _ | _ <;> linarith
        · rcases nb h01 with _ | _ <;> rcases nb h10 with _ | _ <;> linarith
        · rcases nb h00 with _ | _ <;> rcases nb h11 with _ | _ <;> linarith
    linarith
  refine ⟨?_, hc_mem, hcard⟩; change IsCubeDictatorOrConst01 f
  rw [isCubeDictatorOrConst01_iff]
  let S := Finset.univ.filter fun i : ι ↦ cVec i ≠ 0
  rcases S.eq_empty_or_nonempty with hS0 | ⟨i₀, hi₀⟩
  · have hcVec0 : ∀ i : ι, cVec i = 0 := fun i ↦ by
      by_contra hne
      exact Finset.notMem_empty i (hS0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hfc : ∀ x, f x = c := fun x ↦ by simp [f, hcVec0]
    have hc01 : c = 0 ∨ c = 1 := by
      by_contra hc_bad; push Not at hc_bad
      have h1 : (1 : ℝ) ≤ cubeProb Bad := by
        rw [← cubeProb_true (ι := ι)]
        exact cubeProb_mono fun x _ ↦ by dsimp [Bad]; rw [hfc x]; exact hc_bad
      linarith
    rcases hc01 with rfl | rfl <;>
      [exact Or.inl (funext hfc); exact Or.inr (Or.inl (funext hfc))]
  · have hj0 : ∀ j ≠ i₀, cVec j = 0 := fun j hji ↦ by
      by_contra hne
      exact hji (Finset.card_le_one.mp hcard j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        i₀ hi₀)
    have hf_single : ∀ x, f x = c + cVec i₀ * cubeCoord01 i₀ x := fun x ↦ by
      dsimp [f]; rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by rw [hj0 j hji, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    have hpair : (c = 0 ∨ c = 1) ∧ (c + cVec i₀ = 0 ∨ c + cVec i₀ = 1) := by
      by_contra hnot
      have hhalf : (1 / 2 : ℝ) ≤ cubeProb Bad :=
        half_le_cubeProb_of_split_coord i₀ fun x ↦ by
          by_contra hboth; push Not at hboth; obtain ⟨hb0, hb1⟩ := hboth
          have v0 := (not_bad_iff _).mp hb0; rw [hf_single] at v0
          simp only [cubeCoord01_update_self, Bool.false_eq_true, ↓reduceIte, mul_zero,
            add_zero] at v0
          have v1 := (not_bad_iff _).mp hb1; rw [hf_single] at v1
          simp only [cubeCoord01_update_self, ↓reduceIte, mul_one] at v1; exact hnot ⟨v0, v1⟩
      linarith
    have hci0 : cVec i₀ = -1 ∨ cVec i₀ = 1 := (hc_mem i₀).elim Or.inl
      fun h ↦ h.elim (fun h0 ↦ absurd h0 (Finset.mem_filter.mp hi₀).2) Or.inr
    refine Or.inr (Or.inr ⟨i₀, ?_⟩)
    rcases hci0 with hi0_val | hi0_val
    · have hc1 : c = 1 := by rcases hpair with ⟨_ | _, _ | _⟩ <;> linarith
      exact Or.inr (funext fun x ↦ by
        rw [hf_single x, hc1, hi0_val, Pi.sub_apply, Pi.one_apply]; ring)
    · have hc0 : c = 0 := by rcases hpair with ⟨_ | _, _ | _⟩ <;> linarith
      exact Or.inl (funext fun x ↦ by rw [hf_single x, hc0, hi0_val, zero_add, one_mul])

private lemma fkn_cube_linf_of_abs_le (c : ℝ) (cVec : ι → ℝ) {ε : ℝ}
    (hdist : ∀ x : ι → Bool, distZeroOne (c + ∑ i : ι, cVec i * cubeCoord01 i x) ≤ ε)
    (hε : ε < 1 / 4) (hc0 : |c| ≤ ε) :
    IsCubeDictatorOrConst01
      (fun x ↦ roundZeroOne (c + ∑ i : ι, cVec i * cubeCoord01 i x)) := by
  classical
  let f : (ι → Bool) → ℝ := fun x ↦ c + ∑ i : ι, cVec i * cubeCoord01 i x
  let g : (ι → Bool) → ℝ := fun x ↦ roundZeroOne (f x)
  change ∀ x, distZeroOne (f x) ≤ ε at hdist
  change IsCubeDictatorOrConst01 g
  rw [isCubeDictatorOrConst01_iff]
  have hinv : ∀ k : ι, |cVec k| ≤ 2 * ε → ∀ x : ι → Bool,
      g (Function.update x k true) = g (Function.update x k false) := fun k hk x ↦ by
    let x0 := Function.update x k false
    let x1 := Function.update x k true
    have hdf : |f x1 - f x0| ≤ 2 * ε := by
      rw [show f x1 - f x0 = cVec k from cubeAffine01_update_true_sub_false c cVec k x]; exact hk
    have hg0 : |f x0 - roundZeroOne (f x0)| ≤ ε :=
      (abs_sub_roundZeroOne (f x0)).trans_le (hdist x0)
    have hg1 : |f x1 - roundZeroOne (f x1)| ≤ ε :=
      (abs_sub_roundZeroOne (f x1)).trans_le (hdist x1)
    dsimp [g]
    rcases roundZeroOne_mem (f x1) with u1 | u1 <;> rcases roundZeroOne_mem (f x0) with u0 | u0
    · exact u1.trans u0.symm
    · rw [u1, sub_zero] at hg1; rw [u0] at hg0
      linarith [(abs_le.mp hg1).2, (abs_le.mp hg0).1, (abs_le.mp hdf).1]
    · rw [u1] at hg1; rw [u0, sub_zero] at hg0
      linarith [(abs_le.mp hg1).1, (abs_le.mp hg0).2, (abs_le.mp hdf).2]
    · exact u1.trans u0.symm
  let e : ι → (ι → Bool) := fun i ↦ Function.update (fun _ ↦ false) i true
  have hf0 : f (fun _ ↦ false) = c := by simp [f]
  have hfe : ∀ i : ι, f (e i) = c + cVec i := fun i ↦ by
    have hd : f (e i) - f (Function.update (fun _ ↦ false) i false) = cVec i :=
      cubeAffine01_update_true_sub_false c cVec i (fun _ ↦ false)
    rw [Function.update_eq_self i (fun _ ↦ false), hf0] at hd; linarith
  have hlarge_close1 : ∀ i : ι, ¬ |cVec i| ≤ 2 * ε → |c + cVec i - 1| ≤ ε := fun i hi ↦ by
    have hdi := hdist (e i)
    rw [hfe i, distZeroOne_def, min_le_iff] at hdi
    rcases hdi with hci0 | hci1
    · exfalso; refine hi ?_
      calc |cVec i| = |(c + cVec i) - c| := by ring_nf
        _ ≤ |c + cVec i| + |c| := abs_sub _ _
        _ ≤ 2 * ε := by linarith
    · exact hci1
  let S := Finset.univ.filter fun i : ι ↦ ¬ |cVec i| ≤ 2 * ε
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one]; intro i hi j hj; by_contra hij
    have hji : j ≠ i := Ne.symm hij
    have hi1 := hlarge_close1 i (Finset.mem_filter.mp hi).2
    have hj1 := hlarge_close1 j (Finset.mem_filter.mp hj).2
    let e2 := Function.update (e i) j true
    have hfe2 : f e2 = c + cVec i + cVec j := by
      have hd : f e2 - f (Function.update (e i) j false) = cVec j :=
        cubeAffine01_update_true_sub_false c cVec j (e i)
      have hu0 : Function.update (e i) j false = e i :=
        Function.update_eq_self_iff.mpr (by simp [e, hji])
      rw [hu0, hfe i] at hd; linarith
    have hde2 := hdist e2
    rw [hfe2, distZeroOne_def, min_le_iff] at hde2
    rcases hde2 with ha | hb
    · linarith [(abs_le.mp hi1).1, (abs_le.mp hj1).1, (le_abs_self c).trans hc0, (abs_le.mp ha).2]
    · linarith [(abs_le.mp hi1).1, (abs_le.mp hj1).1, (le_abs_self c).trans hc0, (abs_le.mp hb).2]
  have hg0 : g (fun _ ↦ false) = 0 := by
    dsimp [g]; rw [hf0]
    exact roundZeroOne_eq_of_mem_zero_one_of_abs_sub_lt_half (Or.inl rfl)
      (by rw [sub_zero]; linarith)
  rcases S.eq_empty_or_nonempty with hS0 | ⟨i₀, hi₀⟩
  · have hall : ∀ k : ι, |cVec k| ≤ 2 * ε := fun k ↦ by
      by_contra hk
      exact Finset.notMem_empty k (hS0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    have hdep : DependsOnlyOn ∅ g :=
      dependsOnlyOn_of_forall_update_eq fun k _ ↦ hinv k (hall k)
    exact Or.inl (funext fun x ↦ (dependsOnlyOn_iff.mp hdep (y := fun _ ↦ false)
      fun i hi ↦ absurd hi (Finset.notMem_empty i)).trans hg0)
  · have hother : ∀ k ∉ ({i₀} : Finset ι), |cVec k| ≤ 2 * ε := fun k hk ↦ by
      by_contra hnot
      exact hk (Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnot⟩) i₀ hi₀))
    have hdep : DependsOnlyOn {i₀} g :=
      dependsOnlyOn_of_forall_update_eq fun k hk ↦ hinv k (hother k hk)
    have hge1 : g (e i₀) = 1 := by
      dsimp [g]; rw [hfe i₀]
      exact roundZeroOne_eq_of_mem_zero_one_of_abs_sub_lt_half (Or.inr rfl)
        (lt_of_le_of_lt (hlarge_close1 i₀ (Finset.mem_filter.mp hi₀).2) (by linarith))
    refine Or.inr (Or.inr ⟨i₀, Or.inl (funext fun x ↦ ?_)⟩)
    rw [cubeCoord01_def]
    cases hxi : x i₀
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (dependsOnlyOn_iff.mp hdep (y := fun _ ↦ false) fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj]; exact hxi).trans hg0
    · simp only [↓reduceIte]
      exact (dependsOnlyOn_iff.mp hdep (y := e i₀) fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj]; simp [e, hxi]).trans hge1

/-- **$L_\infty$ Friedgut–Kalai–Naor Lemma on the $\{0, 1\}$ Hypercube**: if an affine function
$f(x) = c + \sum_{i \in \iota} c_i x_i$ satisfies $\mathrm{dist}(f(x), \{0, 1\}) \le \varepsilon$
for all $x \in \iota \to \mathrm{Bool}$ with $\varepsilon < 1 / 4$, then
$g(x) = \mathrm{round}(f(x), \{0, 1\})$ belongs to $\{0, 1, x_i, 1 - x_i : i \in \iota\}$. -/
theorem fkn_cube_linf (c : ℝ) (cVec : ι → ℝ) {ε : ℝ}
    (hdist : ∀ x : ι → Bool,
      distZeroOne (c + ∑ i : ι, cVec i * cubeCoord01 i x) ≤ ε)
    (hε : ε < 1 / 4) :
    IsCubeDictatorOrConst01
      (fun x ↦ roundZeroOne (c + ∑ i : ι, cVec i * cubeCoord01 i x)) := by
  have hc_dist : distZeroOne c ≤ ε := by simpa using hdist (fun _ ↦ false)
  rw [distZeroOne_def, min_le_iff] at hc_dist
  rcases hc_dist with hc0 | hc1
  · exact fkn_cube_linf_of_abs_le c cVec hdist hε hc0
  · have hsub_eq : ∀ x : ι → Bool,
        (1 - c) + ∑ i : ι, (-cVec i) * cubeCoord01 i x =
          1 - (c + ∑ i : ι, cVec i * cubeCoord01 i x) := fun x ↦ by
      simp_rw [neg_mul, Finset.sum_neg_distrib]; ring
    have hdist' : ∀ x : ι → Bool,
        distZeroOne ((1 - c) + ∑ i : ι, (-cVec i) * cubeCoord01 i x) ≤ ε := fun x ↦ by
      rw [hsub_eq x, distZeroOne_one_sub]; exact hdist x
    have hc0' : |1 - c| ≤ ε := by rw [abs_sub_comm]; exact hc1
    have hcomp := fkn_cube_linf_of_abs_le (1 - c) (fun i ↦ -cVec i) hdist' hε hc0'
    have hround : (fun x ↦ roundZeroOne (c + ∑ i : ι, cVec i * cubeCoord01 i x)) =
        1 - fun x ↦ roundZeroOne ((1 - c) + ∑ i : ι, (-cVec i) * cubeCoord01 i x) :=
      funext fun x ↦ by
        rw [Pi.sub_apply, Pi.one_apply, hsub_eq x,
          roundZeroOne_one_sub_of_distZeroOne_lt_half (lt_of_le_of_lt (hdist x) (by linarith)),
          sub_sub_self]
    rw [hround]; exact hcomp.one_sub

end CubeFKN

/-! ### Sharpness Witnesses at Threshold $1 / 4$ -/

section SharpnessWitnesses

/-- **Sharpness of Threshold $1 / 4$ in $L_0$ and $L_\infty$ Cube FKN**: on
$\mathrm{Fin}\,2 \to \mathrm{Bool}$, $x_0 + x_1$ satisfies $\Pr[f \notin \{0, 1\}] = 1 / 4$ while
not belonging to $\{0, 1, x_0, x_1, 1 - x_0, 1 - x_1\}$, and $-1 / 4 + (1 / 2)x_0 + (1 / 2)x_1$
satisfies $\mathrm{dist}(f(x), \{0, 1\}) \le 1 / 4$ everywhere while its $\{0, 1\}$-rounding
$x_0 x_1$ does not belong to $\{0, 1, x_0, x_1, 1 - x_0, 1 - x_1\}$. -/
theorem exists_cube_l0_linf_counterexample_quarter :
    (∃ (c : ℝ) (cVec : Fin 2 → ℝ),
      let f : (Fin 2 → Bool) → ℝ := fun x ↦ c + ∑ i : Fin 2, cVec i * cubeCoord01 i x
      cubeProb (fun x ↦ f x ≠ 0 ∧ f x ≠ 1) = 1 / 4 ∧
      ¬ IsCubeDictatorOrConst01 f) ∧
    (∃ (c : ℝ) (cVec : Fin 2 → ℝ),
      let f : (Fin 2 → Bool) → ℝ := fun x ↦ c + ∑ i : Fin 2, cVec i * cubeCoord01 i x
      (∀ x : Fin 2 → Bool, distZeroOne (f x) ≤ 1 / 4) ∧
      ¬ IsCubeDictatorOrConst01 (fun x ↦ roundZeroOne (f x))) := by
  refine ⟨⟨0, fun _ ↦ 1, ?_, ?_⟩, ⟨-(1 / 4), fun _ ↦ 1 / 2, ?_, ?_⟩⟩
  · rw [cubeProb_def, cubeExpect_def, Fintype.card_fin,
      Finset.sum_eq_single (fun _ ↦ true)
        (fun x _ hx ↦ ?_) (fun hm ↦ absurd (@Finset.mem_univ _ instFintypeBoolCube _) hm)]
    · simp only [Fin.sum_univ_two, zero_add, one_mul, cubeCoord01_def]; norm_num
    · simp only [Fin.sum_univ_two, zero_add, one_mul, cubeCoord01_def]
      cases h0 : x 0 <;> cases h1 : x 1
      · norm_num
      · norm_num
      · norm_num
      · exact absurd (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)) hx
  · intro hf
    have hbool := isBooleanValued_iff.mp hf.isBooleanValued (fun _ ↦ true)
    simp at hbool
  · intro x; simp only [Fin.sum_univ_two, cubeCoord01_def, distZeroOne_def]
    cases x 0 <;> cases x 1 <;> norm_num
  · intro hg
    let x00 : Fin 2 → Bool := fun _ ↦ false; let x11 : Fin 2 → Bool := fun _ ↦ true
    let x10 : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
    let x01 : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
    let G : (Fin 2 → Bool) → ℝ := fun x ↦
      roundZeroOne (-(1 / 4) + ∑ i : Fin 2, (1 / 2 : ℝ) * cubeCoord01 i x)
    change IsCubeDictatorOrConst01 G at hg; rw [isCubeDictatorOrConst01_iff] at hg
    have hsumG : G x00 + G x11 ≠ G x10 + G x01 := by
      simp only [G, x00, x11, x10, x01, Fin.sum_univ_two, cubeCoord01_def, roundZeroOne_def]
      norm_num
    rcases hg with h | h | ⟨i, h | h⟩
    · rw [h] at hsumG; norm_num [Pi.zero_apply] at hsumG
    · rw [h] at hsumG; norm_num [Pi.one_apply] at hsumG
    · rw [h] at hsumG; fin_cases i <;> norm_num [x00, x11, x10, x01, cubeCoord01_def] at hsumG
    · rw [h] at hsumG
      fin_cases i <;>
        norm_num [Pi.sub_apply, Pi.one_apply, x00, x11, x10, x01, cubeCoord01_def] at hsumG

end SharpnessWitnesses

end Papers.arxiv_2107_07833
