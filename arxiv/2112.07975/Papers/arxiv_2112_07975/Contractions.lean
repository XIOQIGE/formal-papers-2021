module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Damianos Iosifidis, "Solving Linear Tensor Equations II: Including Parity Odd Terms in
4-dimensions", arXiv:2112.07975 (staged 2021-12-15), https://arxiv.org/abs/2112.07975.
Original paper copyright (c) 2021 Damianos Iosifidis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2112_07975.Defs
public import Papers.arxiv_2112_07975.Matrices

/-!
# Metric Contractions, Trace System Inversion, and Appendix C Levi-Civita Identities

This module formalizes the trace-contraction identities and double Levi-Civita contraction
identities for $4$-dimensional rank-$3$ covariant tensors on `(V, g, o)` with `g` symmetric
nondegenerate, `Module.finrank ℝ V = 4`, and orientation `o : Orientation ℝ V (Fin 4)`:

- Metric traces `trace1`, `trace2`, `trace3` and axial pseudo-trace `axialTrace` of all
  permutation operators `perm1Op`–`perm5Op`, metric-covector builders `covectorMetric1`–`3`,
  Levi-Civita-covector builder `epsCovector`, and parity-odd dualizations `parityDual1`–`3`.
- The $4 \times 4$ trace linear system `traceMatrix_mulVec_traceVec` (`\Gamma X = Y`) and its
  inversion `traceVec_eq_inv_mulVec` when `det(\Gamma) \neq 0`.
- The double Levi-Civita contraction operator `epsContract₁₂`
  ($\varepsilon^{\alpha\mu}{}_{\beta\gamma} T_{\alpha\mu\nu}$) and the seven double-contraction
  identities of Appendix C.

## Main declarations

- `Papers.arxiv_2112_07975.trace1_perm1Op`, `trace2_perm1Op`, `trace3_perm1Op`, and variants for
  `perm2Op`–`perm5Op`: trace permutations under $S_3$.
- `Papers.arxiv_2112_07975.trace1_covectorMetric1`–`trace3_covectorMetric3`,
  `Papers.arxiv_2112_07975.trace1_epsCovector`–`trace3_epsCovector`.
- `Papers.arxiv_2112_07975.trace1_parityDual1`–`trace3_parityDual3` and
  `Papers.arxiv_2112_07975.axialTrace_parityDual1`–`axialTrace_parityDual3`.
- `Papers.arxiv_2112_07975.traceVec`, `Papers.arxiv_2112_07975.traceMatrix_mulVec_traceVec`,
  `Papers.arxiv_2112_07975.traceVec_eq_inv_mulVec`: the $4 \times 4$ trace system and its
  inversion.
- `Papers.arxiv_2112_07975.epsContract₁₂`,
  `Papers.arxiv_2112_07975.epsContract₁₂_parityDual1`–`3`,
  `Papers.arxiv_2112_07975.epsContract₁₂_perm1Op_parityDual1`–`3`: Appendix C double Levi-Civita
  contraction identities.

## Source correspondence

- Section 2 (line 107): `trace1_parityDual1`–`trace3_parityDual3`.
- Section 3 (`\label{tr}`, lines 179–211): `traceMatrix_mulVec_traceVec`,
  `traceVec_eq_inv_mulVec`.
- Appendix C (lines 392–421): `epsContract₁₂_perm2Op_of_skew`, `epsContract₁₂_parityDual1`–`3`,
  `epsContract₁₂_perm1Op_parityDual1`–`3`.

## Formalization Notes

None for the contraction identities proved here (`traceMatrix` uses the corrected $4 \times 4$
matrix from `Matrices.lean`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2112_07975

noncomputable section

section ContractionHelpers

private lemma alt4_swap01 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c d : V) : φ ![a, b, c, d] = -φ ![b, a, c, d] := by
  have h : ![a, b, c, d] = ![b, a, c, d] ∘ Equiv.swap (0 : Fin 4) 1 := by
    ext k; fin_cases k <;> rfl
  rw [h, φ.map_swap _ (by decide : (0 : Fin 4) ≠ 1)]

private lemma alt4_swap12 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c d : V) : φ ![a, b, c, d] = -φ ![a, c, b, d] := by
  have h : ![a, b, c, d] = ![a, c, b, d] ∘ Equiv.swap (1 : Fin 4) 2 := by
    ext k; fin_cases k <;> rfl
  rw [h, φ.map_swap _ (by decide : (1 : Fin 4) ≠ 2)]

private lemma alt4_swap23 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c d : V) : φ ![a, b, c, d] = -φ ![a, b, d, c] := by
  have h : ![a, b, c, d] = ![a, b, d, c] ∘ Equiv.swap (2 : Fin 4) 3 := by
    ext k; fin_cases k <;> rfl
  rw [h, φ.map_swap _ (by decide : (2 : Fin 4) ≠ 3)]

private lemma alt4_cycle3_123 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c d : V) : φ ![a, c, d, b] = φ ![a, b, c, d] := by
  rw [alt4_swap23 φ a c d b, alt4_swap12 φ a c b d]; ring

private lemma alt4_cycle4_front {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c d : V) : φ ![a, b, c, d] = -φ ![d, a, b, c] := by
  rw [alt4_swap23 φ a b c d, alt4_swap12 φ a b d c, alt4_swap01 φ a d b c]; ring

private lemma alt4_move2_to_0 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c d : V) : φ ![a, b, c, d] = φ ![c, a, b, d] := by
  rw [alt4_swap12 φ a b c d, alt4_swap01 φ a c b d]; ring

private lemma alt4_swap01_23 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c d : V) : φ ![a, b, c, d] = φ ![c, d, a, b] := by
  rw [alt4_move2_to_0 φ a b c d, alt4_swap12 φ c a b d, alt4_swap23 φ c b a d,
    alt4_swap12 φ c b d a, alt4_swap23 φ c d b a]; ring

private lemma alt4_self12 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c : V) : φ ![a, b, b, c] = 0 := by
  have h := alt4_swap12 φ a b b c; linarith

private lemma alt4_self23 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c : V) : φ ![a, b, c, c] = 0 := by
  have h := alt4_swap23 φ a b c c; linarith

private lemma alt4_self13 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a b c : V) : φ ![a, b, c, b] = 0 := by
  rw [alt4_swap23 φ a b c b]; simp [alt4_self12]

private lemma alt4_smul0 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (r : ℝ) (a b c d : V) :
    φ ![r • a, b, c, d] = r * φ ![a, b, c, d] := by
  have h0 : ![r • a, b, c, d] = Function.update ![a, b, c, d] 0 (r • a) := by
    ext t; fin_cases t <;> rfl
  have h1 : Function.update ![a, b, c, d] 0 a = ![a, b, c, d] := by ext t; fin_cases t <;> rfl
  rw [h0, φ.map_update_smul, h1, smul_eq_mul]

private lemma alt4_smul1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (r : ℝ) (a b c d : V) :
    φ ![a, r • b, c, d] = r * φ ![a, b, c, d] := by
  have h0 : ![a, r • b, c, d] = Function.update ![a, b, c, d] 1 (r • b) := by
    ext t; fin_cases t <;> rfl
  have h1 : Function.update ![a, b, c, d] 1 b = ![a, b, c, d] := by ext t; fin_cases t <;> rfl
  rw [h0, φ.map_update_smul, h1, smul_eq_mul]

private lemma dualBasis_eq_pseudo {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (k : ι) :
    g.dualBasis hnd b k = ε k • b k := by
  have hfn : (g.dualBasis hnd b : ι → V) = fun i ↦ ε i • b i :=
    (g.dualBasis_eq_iff hnd b _).2 fun i j ↦ by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hb]
      by_cases hij : i = j
      · subst hij; simpa [sq] using hε i
      · simp [hij, Ne.symm hij]
  exact congrFun hfn k

private lemma sum_dualBasis_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (u : V) :
    ∑ k : ι, g u (b k) • g.dualBasis hnd b k = u := by
  conv_rhs => rw [← (g.dualBasis hnd b).sum_repr u]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [g.dualBasis_repr_apply]

private lemma sum_covector_dual_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (f : Module.Dual ℝ V) (u : V) :
    ∑ k : ι, f (g.dualBasis hnd b k) * g u (b k) = f u := by
  calc ∑ k : ι, f (g.dualBasis hnd b k) * g u (b k)
      = f (∑ k : ι, g u (b k) • g.dualBasis hnd b k) := by simp [map_sum, map_smul, mul_comm]
    _ = f u := by rw [sum_dualBasis_smul]

private lemma sum_covector_dual_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (f : Module.Dual ℝ V) (u : V) :
    ∑ k : ι, f (b k) * g (g.dualBasis hnd b k) u = f u := by
  have h := sum_dualBasis_smul g hnd (g.dualBasis hnd b) u
  simp_rw [g.dualBasis_dualBasis hnd hg b, hg.eq u] at h
  calc ∑ k : ι, f (b k) * g (g.dualBasis hnd b k) u
      = f (∑ k : ι, g (g.dualBasis hnd b k) u • b k) := by simp [map_sum, map_smul, mul_comm]
    _ = f u := by rw [h]

private lemma sum_pseudo_mul_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (j : ι) (f : ι → ℝ) :
    ∑ i : ι, ε i * g (b i) (b j) * f i = f j := by
  rw [Finset.sum_eq_single j]
  · rw [hb j j, ite_eq_left rfl]; linear_combination f j * hε j
  · intro i _ hij; simp [hb i j, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma sum_pseudoOrthonormal_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (u : V) :
    ∑ k : ι, (ε k * g u (b k)) • b k = u := by
  conv_rhs => rw [← b.sum_repr u]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hgu : g u (b k) = ∑ i : ι, b.repr u i * g (b i) (b k) := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hgu, Finset.mul_sum, Finset.sum_eq_single k]
  · rw [hb k k, ite_eq_left rfl]; linear_combination b.repr u k * hε k
  · intro i _ hik; simp [hb i k, hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma sum_pseudoOrthonormal_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0) (f : Module.Dual ℝ V) (u : V) :
    ∑ k : ι, ε k * f (b k) * g u (b k) = f u := by
  calc ∑ k : ι, ε k * f (b k) * g u (b k)
      = f (∑ k : ι, (ε k * g u (b k)) • b k) := by
          simp only [map_sum, map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = f u := by rw [sum_pseudoOrthonormal_smul g b ε hε hb u]

private lemma sum_rank3_pseudo1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    ∑ k : ι, ε k * g u (b k) * N (b k) v w = N u v w := by
  calc ∑ k : ι, ε k * g u (b k) * N (b k) v w
      = N (∑ k : ι, (ε k * g u (b k)) • b k) v w := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ = N u v w := by rw [sum_pseudoOrthonormal_smul g b ε hε hb u]

private lemma sum_rank3_pseudo2 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    ∑ k : ι, ε k * g v (b k) * N u (b k) w = N u v w := by
  calc ∑ k : ι, ε k * g v (b k) * N u (b k) w
      = N u (∑ k : ι, (ε k * g v (b k)) • b k) w := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ = N u v w := by rw [sum_pseudoOrthonormal_smul g b ε hε hb v]

private lemma sum_rank3_pseudo3 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    ∑ k : ι, ε k * g w (b k) * N u v (b k) = N u v w := by
  calc ∑ k : ι, ε k * g w (b k) * N u v (b k)
      = N u v (∑ k : ι, (ε k * g w (b k)) • b k) := by
          simp only [map_sum, map_smul, smul_eq_mul]
    _ = N u v w := by rw [sum_pseudoOrthonormal_smul g b ε hε hb w]

private lemma sum4_swap_12_34 {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end ContractionHelpers

section TraceIdentities

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {g : LinearMap.BilinForm ℝ V} (hnd : g.Nondegenerate)

/-- First trace of `perm1Op N` equals `trace3 N`. -/
@[simp] theorem trace1_perm1Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace1 g hnd (perm1Op N) = trace3 g hnd N := by
  ext w; rw [trace1_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace3_eq_sum_dualBasis g hnd N (Module.finBasis ℝ V)]; rfl

/-- Third trace of `perm2Op N` equals `trace1 N`. -/
@[simp] theorem trace3_perm2Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace3 g hnd (perm2Op N) = trace1 g hnd N := by
  ext u; rw [trace3_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace1_eq_sum_dualBasis g hnd N (Module.finBasis ℝ V)]; rfl

/-- First trace of `perm3Op N` equals `trace2 N`. -/
@[simp] theorem trace1_perm3Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace1 g hnd (perm3Op N) = trace2 g hnd N := by
  ext w; rw [trace1_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace2_eq_sum_dualBasis g hnd N (Module.finBasis ℝ V)]; rfl

/-- Second trace of `perm3Op N` equals `trace1 N`. -/
@[simp] theorem trace2_perm3Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace2 g hnd (perm3Op N) = trace1 g hnd N := by
  ext v; rw [trace2_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace1_eq_sum_dualBasis g hnd N (Module.finBasis ℝ V)]; rfl

/-- Second trace of `perm5Op N` equals `trace3 N`. -/
@[simp] theorem trace2_perm5Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace2 g hnd (perm5Op N) = trace3 g hnd N := by
  ext v; rw [trace2_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace3_eq_sum_dualBasis g hnd N (Module.finBasis ℝ V)]; rfl

/-- Third trace of `perm5Op N` equals `trace2 N`. -/
@[simp] theorem trace3_perm5Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace3 g hnd (perm5Op N) = trace2 g hnd N := by
  ext u; rw [trace3_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace2_eq_sum_dualBasis g hnd N (Module.finBasis ℝ V)]; rfl

/-- Third trace of `covectorMetric1 g f` equals `f`. -/
@[simp] theorem trace3_covectorMetric1 (f : Module.Dual ℝ V) :
    trace3 g hnd (covectorMetric1 g f) = f := by
  ext u; rw [trace3_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V)]
  simpa only [covectorMetric1_apply] using sum_covector_dual_left g hnd (Module.finBasis ℝ V) f u

/-- Second trace of `covectorMetric3 g f` equals `f`. -/
@[simp] theorem trace2_covectorMetric3 (f : Module.Dual ℝ V) :
    trace2 g hnd (covectorMetric3 g f) = f := by
  ext v; rw [trace2_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V)]
  simpa only [covectorMetric3_apply] using sum_covector_dual_left g hnd (Module.finBasis ℝ V) f v

/-- Second trace of `covectorMetric1 g f` in dimension `4` equals `4 • f`. -/
theorem trace2_covectorMetric1 (hdim : Module.finrank ℝ V = 4) (f : Module.Dual ℝ V) :
    trace2 g hnd (covectorMetric1 g f) = (4 : ℝ) • f := by
  ext v; rw [trace2_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V)]
  simp only [covectorMetric1_apply, ← Finset.mul_sum,
    g.sum_apply_dualBasis_self hnd (Module.finBasis ℝ V), hdim, Nat.cast_ofNat,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- First trace of `covectorMetric2 g f` in dimension `4` equals `4 • f`. -/
theorem trace1_covectorMetric2 (hdim : Module.finrank ℝ V = 4) (f : Module.Dual ℝ V) :
    trace1 g hnd (covectorMetric2 g f) = (4 : ℝ) • f := by
  ext w; rw [trace1_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V)]
  simp only [covectorMetric2_apply, ← Finset.mul_sum,
    g.sum_apply_dualBasis_self hnd (Module.finBasis ℝ V), hdim, Nat.cast_ofNat,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- Third trace of `covectorMetric3 g f` in dimension `4` equals `4 • f`. -/
theorem trace3_covectorMetric3 (hdim : Module.finrank ℝ V = 4) (f : Module.Dual ℝ V) :
    trace3 g hnd (covectorMetric3 g f) = (4 : ℝ) • f := by
  ext u; rw [trace3_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V)]
  simp only [covectorMetric3_apply, ← Finset.mul_sum,
    g.sum_apply_dualBasis_self hnd (Module.finBasis ℝ V), hdim, Nat.cast_ofNat,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

section SymmTraces

variable (hg : g.IsSymm)
include hg

/-- Second trace of `perm1Op N` equals `trace1 N`. -/
theorem trace2_perm1Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace2 g hnd (perm1Op N) = trace1 g hnd N := by
  ext v; rw [trace2_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace1_eq_sum_dualBasis_symm g hnd hg N (Module.finBasis ℝ V)]; rfl

/-- Third trace of `perm1Op N` equals `trace2 N`. -/
theorem trace3_perm1Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace3 g hnd (perm1Op N) = trace2 g hnd N := by
  ext u; rw [trace3_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace2_eq_sum_dualBasis_symm g hnd hg N (Module.finBasis ℝ V)]; rfl

/-- First trace of `perm2Op N` equals `trace2 N`. -/
theorem trace1_perm2Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace1 g hnd (perm2Op N) = trace2 g hnd N := by
  ext w; rw [trace1_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace2_eq_sum_dualBasis_symm g hnd hg N (Module.finBasis ℝ V)]; rfl

/-- Second trace of `perm2Op N` equals `trace3 N`. -/
theorem trace2_perm2Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace2 g hnd (perm2Op N) = trace3 g hnd N := by
  ext v; rw [trace2_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace3_eq_sum_dualBasis_symm g hnd hg N (Module.finBasis ℝ V)]; rfl

/-- Third trace of `perm3Op N` equals `trace3 N`. -/
theorem trace3_perm3Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace3 g hnd (perm3Op N) = trace3 g hnd N := by
  ext u; rw [trace3_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace3_eq_sum_dualBasis_symm g hnd hg N (Module.finBasis ℝ V)]; rfl

/-- First trace of `perm4Op N` equals `trace3 N`. -/
theorem trace1_perm4Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace1 g hnd (perm4Op N) = trace3 g hnd N := by
  ext w; rw [trace1_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace3_eq_sum_dualBasis_symm g hnd hg N (Module.finBasis ℝ V)]; rfl

/-- Second trace of `perm4Op N` equals `trace2 N`. -/
theorem trace2_perm4Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace2 g hnd (perm4Op N) = trace2 g hnd N := by
  ext v; rw [trace2_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace2_eq_sum_dualBasis_symm g hnd hg N (Module.finBasis ℝ V)]; rfl

/-- Third trace of `perm4Op N` equals `trace1 N`. -/
theorem trace3_perm4Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace3 g hnd (perm4Op N) = trace1 g hnd N := by
  ext u; rw [trace3_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace1_eq_sum_dualBasis_symm g hnd hg N (Module.finBasis ℝ V)]; rfl

/-- First trace of `perm5Op N` equals `trace1 N`. -/
theorem trace1_perm5Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace1 g hnd (perm5Op N) = trace1 g hnd N := by
  ext w; rw [trace1_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace1_eq_sum_dualBasis_symm g hnd hg N (Module.finBasis ℝ V)]; rfl

/-- First trace of `covectorMetric1 g f` equals `f`. -/
theorem trace1_covectorMetric1 (f : Module.Dual ℝ V) :
    trace1 g hnd (covectorMetric1 g f) = f := by
  ext w; rw [trace1_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V)]
  simpa only [covectorMetric1_apply] using sum_covector_dual_right hg hnd (Module.finBasis ℝ V) f w

/-- Second trace of `covectorMetric2 g f` equals `f`. -/
theorem trace2_covectorMetric2 (f : Module.Dual ℝ V) :
    trace2 g hnd (covectorMetric2 g f) = f := by
  ext v; rw [trace2_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V)]
  simpa only [covectorMetric2_apply] using sum_covector_dual_right hg hnd (Module.finBasis ℝ V) f v

/-- Third trace of `covectorMetric2 g f` equals `f`. -/
theorem trace3_covectorMetric2 (f : Module.Dual ℝ V) :
    trace3 g hnd (covectorMetric2 g f) = f := by
  ext u; rw [trace3_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V)]
  simp only [covectorMetric2_apply]; simp_rw [hg.eq u]
  exact sum_covector_dual_right hg hnd (Module.finBasis ℝ V) f u

/-- First trace of `covectorMetric3 g f` equals `f`. -/
theorem trace1_covectorMetric3 (f : Module.Dual ℝ V) :
    trace1 g hnd (covectorMetric3 g f) = f := by
  ext w; rw [trace1_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V)]
  simp only [covectorMetric3_apply]; simp_rw [hg.eq _ w]
  exact sum_covector_dual_left g hnd (Module.finBasis ℝ V) f w

section Dim4Traces

variable (hdim : Module.finrank ℝ V = 4) (o : Orientation ℝ V (Fin 4))
include hnd

/-- First trace of `epsCovector` vanishes. -/
theorem trace1_epsCovector (f : Module.Dual ℝ V) :
    trace1 g hnd (epsCovector g hnd hdim o f) = 0 := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext w; rw [trace1_eq_sum_pseudoOrthonormal g hnd _ b ε hε hb]
  simp [epsCovector_apply, alt4_self12]

/-- Second trace of `epsCovector` vanishes. -/
theorem trace2_epsCovector (f : Module.Dual ℝ V) :
    trace2 g hnd (epsCovector g hnd hdim o f) = 0 := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext v; rw [trace2_eq_sum_pseudoOrthonormal g hnd _ b ε hε hb]
  simp [epsCovector_apply, alt4_self13]

/-- Third trace of `epsCovector` vanishes. -/
theorem trace3_epsCovector (f : Module.Dual ℝ V) :
    trace3 g hnd (epsCovector g hnd hdim o f) = 0 := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext u; rw [trace3_eq_sum_pseudoOrthonormal g hnd _ b ε hε hb]
  simp [epsCovector_apply, alt4_self23]

/-- Axial pseudo-trace is invariant under `perm1Op`. -/
theorem axialTrace_perm1Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    axialTrace g hnd hdim o (perm1Op N) = axialTrace g hnd hdim o N := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext u
  rw [axialTrace_eq_sum_pseudoOrthonormal g hnd hdim o _ b ε hε hb,
    axialTrace_eq_sum_pseudoOrthonormal g hnd hdim o N b ε hε hb]
  simp only [perm1Op_apply]
  calc ∑ i, ∑ j, ∑ k,
          ε i * ε j * ε k * g.volumeForm hdim o ![u, b i, b j, b k] * N (b k) (b i) (b j)
      = ∑ i, ∑ j, ∑ k,
          ε k * ε i * ε j * g.volumeForm hdim o ![u, b k, b i, b j] * N (b k) (b i) (b j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ ?_
          rw [alt4_cycle3_123 (g.volumeForm hdim o) u (b k) (b i) (b j)]; ring
    _ = ∑ i, ∑ k, ∑ j,
          ε k * ε i * ε j * g.volumeForm hdim o ![u, b k, b i, b j] * N (b k) (b i) (b j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j,
          ε k * ε i * ε j * g.volumeForm hdim o ![u, b k, b i, b j] * N (b k) (b i) (b j) :=
          Finset.sum_comm

/-- Axial pseudo-trace is invariant under `perm2Op`. -/
theorem axialTrace_perm2Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    axialTrace g hnd hdim o (perm2Op N) = axialTrace g hnd hdim o N := by
  have hcomp : perm2Op N = perm1Op (perm1Op N) := by ext u v w; rfl
  rw [hcomp, axialTrace_perm1Op hnd hg hdim o, axialTrace_perm1Op hnd hg hdim o]

/-- Axial pseudo-trace negates under `perm3Op`. -/
theorem axialTrace_perm3Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    axialTrace g hnd hdim o (perm3Op N) = -axialTrace g hnd hdim o N := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext u
  rw [axialTrace_eq_sum_pseudoOrthonormal g hnd hdim o _ b ε hε hb, LinearMap.neg_apply,
    axialTrace_eq_sum_pseudoOrthonormal g hnd hdim o N b ε hε hb, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [perm3Op_apply, alt4_swap23 (g.volumeForm hdim o) u (b i) (b k) (b j)]; ring

/-- Axial pseudo-trace negates under `perm4Op`. -/
theorem axialTrace_perm4Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    axialTrace g hnd hdim o (perm4Op N) = -axialTrace g hnd hdim o N := by
  have hcomp : perm4Op N = perm3Op (perm2Op N) := by ext u v w; rfl
  rw [hcomp, axialTrace_perm3Op hnd hg hdim o, axialTrace_perm2Op hnd hg hdim o]

/-- Axial pseudo-trace negates under `perm5Op`. -/
theorem axialTrace_perm5Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    axialTrace g hnd hdim o (perm5Op N) = -axialTrace g hnd hdim o N := by
  have hcomp : perm5Op N = perm3Op (perm1Op N) := by ext u v w; rfl
  rw [hcomp, axialTrace_perm3Op hnd hg hdim o, axialTrace_perm1Op hnd hg hdim o]

/-- First trace of `parityDual1 N` equals `-axialTrace N`. -/
theorem trace1_parityDual1 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace1 g hnd (parityDual1 g hnd hdim o N) = -axialTrace g hnd hdim o N := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext u
  rw [trace1_eq_sum_pseudoOrthonormal g hnd _ b ε hε hb, LinearMap.neg_apply,
    axialTrace_eq_sum_pseudoOrthonormal g hnd hdim o N b ε hε hb, ← Finset.sum_neg_distrib]
  calc ∑ k, ε k * parityDual1 g hnd hdim o N (b k) (b k) u
      = ∑ k, ∑ i, ∑ j, ε i * ε j * ε k *
          g.volumeForm hdim o ![b i, b j, b k, u] * N (b i) (b j) (b k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [parityDual1_eq_sum_pseudoOrthonormal g hnd hdim o N b ε hε hb, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ∑ j, ∑ k, ε i * ε j * ε k *
          g.volumeForm hdim o ![b i, b j, b k, u] * N (b i) (b j) (b k) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [alt4_cycle4_front (g.volumeForm hdim o) (b i) (b j) (b k) u]; ring

/-- Second trace of `parityDual1 N` equals `axialTrace N`. -/
theorem trace2_parityDual1 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace2 g hnd (parityDual1 g hnd hdim o N) = axialTrace g hnd hdim o N := by
  ext u
  rw [trace2_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V)]
  have hneg : ∑ k, parityDual1 g hnd hdim o N (g.dualBasis hnd (Module.finBasis ℝ V) k) u
        (Module.finBasis ℝ V k) =
      -∑ k, parityDual1 g hnd hdim o N (g.dualBasis hnd (Module.finBasis ℝ V) k)
        (Module.finBasis ℝ V k) u := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ parityDual1_swap g hnd hdim o N _ u _
  rw [hneg, ← trace1_eq_sum_dualBasis g hnd _ (Module.finBasis ℝ V),
    trace1_parityDual1 hnd hg hdim o N]
  simp

/-- Third trace of `parityDual1 N` vanishes. -/
theorem trace3_parityDual1 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace3 g hnd (parityDual1 g hnd hdim o N) = 0 := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext w; rw [trace3_eq_sum_pseudoOrthonormal g hnd _ b ε hε hb]; simp [parityDual1_self]

/-- First trace of `parityDual2 N` equals `axialTrace N`. -/
theorem trace1_parityDual2 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace1 g hnd (parityDual2 g hnd hdim o N) = axialTrace g hnd hdim o N := by
  rw [parityDual2_def, LinearMap.comp_apply, trace1_parityDual1 hnd hg hdim o,
    axialTrace_perm3Op hnd hg hdim o, neg_neg]

/-- Second trace of `parityDual2 N` equals `-axialTrace N`. -/
theorem trace2_parityDual2 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace2 g hnd (parityDual2 g hnd hdim o N) = -axialTrace g hnd hdim o N := by
  rw [parityDual2_def, LinearMap.comp_apply, trace2_parityDual1 hnd hg hdim o,
    axialTrace_perm3Op hnd hg hdim o]

/-- Third trace of `parityDual2 N` vanishes. -/
theorem trace3_parityDual2 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace3 g hnd (parityDual2 g hnd hdim o N) = 0 := by
  rw [parityDual2_def, LinearMap.comp_apply, trace3_parityDual1 hnd hg hdim o]

/-- First trace of `parityDual3 N` equals `-axialTrace N`. -/
theorem trace1_parityDual3 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace1 g hnd (parityDual3 g hnd hdim o N) = -axialTrace g hnd hdim o N := by
  rw [parityDual3_def, LinearMap.comp_apply, trace1_parityDual1 hnd hg hdim o,
    axialTrace_perm1Op hnd hg hdim o]

/-- Second trace of `parityDual3 N` equals `axialTrace N`. -/
theorem trace2_parityDual3 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace2 g hnd (parityDual3 g hnd hdim o N) = axialTrace g hnd hdim o N := by
  rw [parityDual3_def, LinearMap.comp_apply, trace2_parityDual1 hnd hg hdim o,
    axialTrace_perm1Op hnd hg hdim o]

/-- Third trace of `parityDual3 N` vanishes. -/
theorem trace3_parityDual3 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    trace3 g hnd (parityDual3 g hnd hdim o N) = 0 := by
  rw [parityDual3_def, LinearMap.comp_apply, trace3_parityDual1 hnd hg hdim o]

/-- Axial pseudo-trace of `covectorMetric1 g f` vanishes. -/
theorem axialTrace_covectorMetric1 (f : Module.Dual ℝ V) :
    axialTrace g hnd hdim o (covectorMetric1 g f) = 0 := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext u; rw [axialTrace_eq_sum_pseudoOrthonormal g hnd hdim o _ b ε hε hb]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [covectorMetric1_apply, hb]
  by_cases hik : i = k
  · subst hik; simp [alt4_self13]
  · simp [hik]

/-- Axial pseudo-trace of `covectorMetric2 g f` vanishes. -/
theorem axialTrace_covectorMetric2 (f : Module.Dual ℝ V) :
    axialTrace g hnd hdim o (covectorMetric2 g f) = 0 := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext u; rw [axialTrace_eq_sum_pseudoOrthonormal g hnd hdim o _ b ε hε hb]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [covectorMetric2_apply, hb]
  by_cases hij : i = j
  · subst hij; simp [alt4_self12]
  · simp [hij]

/-- Axial pseudo-trace of `covectorMetric3 g f` vanishes. -/
theorem axialTrace_covectorMetric3 (f : Module.Dual ℝ V) :
    axialTrace g hnd hdim o (covectorMetric3 g f) = 0 := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext u; rw [axialTrace_eq_sum_pseudoOrthonormal g hnd hdim o _ b ε hε hb]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [covectorMetric3_apply, hb]
  by_cases hjk : j = k
  · subst hjk; simp [alt4_self23]
  · simp [hjk]

/-- Axial pseudo-trace of `epsCovector` equals `6 (-1)^s • f`. -/
theorem axialTrace_epsCovector (f : Module.Dual ℝ V) :
    axialTrace g hnd hdim o (epsCovector g hnd hdim o f) =
      (6 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap) • f := by
  obtain ⟨b, _, _, _, _, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext u; rw [axialTrace_eq_sum_dualBasis g hnd hdim o _ b u, LinearMap.smul_apply, smul_eq_mul]
  have hrew :
      (∑ i, ∑ j, ∑ k, g.volumeForm hdim o ![u, b i, b j, b k] *
          epsCovector g hnd hdim o f (g.dualBasis hnd b i) (g.dualBasis hnd b j)
            (g.dualBasis hnd b k)) =
        ∑ i, ∑ j, ∑ k,
          g.volumeForm hdim o
            (Fin.cons (g.dualBasis hnd b i) (Fin.cons (g.dualBasis hnd b j)
              (Fin.cons (g.dualBasis hnd b k) ![g.metricSharp hnd f]))) *
          g.volumeForm hdim o (Fin.cons (b i) (Fin.cons (b j) (Fin.cons (b k) ![u]))) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [epsCovector_apply]
    have h1 : g.volumeForm hdim o ![u, b i, b j, b k] =
        -g.volumeForm hdim o (Fin.cons (b i) (Fin.cons (b j) (Fin.cons (b k) ![u]))) := by
      have heq : Fin.cons (b i) (Fin.cons (b j) (Fin.cons (b k) ![u])) = ![b i, b j, b k, u] := by
        ext t; fin_cases t <;> rfl
      rw [heq, alt4_cycle4_front (g.volumeForm hdim o) (b i) (b j) (b k) u]; ring
    have h2 : g.volumeForm hdim o ![g.metricSharp hnd f, g.dualBasis hnd b i,
          g.dualBasis hnd b j, g.dualBasis hnd b k] =
        -g.volumeForm hdim o (Fin.cons (g.dualBasis hnd b i) (Fin.cons (g.dualBasis hnd b j)
          (Fin.cons (g.dualBasis hnd b k) ![g.metricSharp hnd f]))) := by
      have heq : Fin.cons (g.dualBasis hnd b i) (Fin.cons (g.dualBasis hnd b j)
          (Fin.cons (g.dualBasis hnd b k) ![g.metricSharp hnd f])) =
          ![g.dualBasis hnd b i, g.dualBasis hnd b j, g.dualBasis hnd b k,
            g.metricSharp hnd f] := by ext t; fin_cases t <;> rfl
      rw [heq, alt4_cycle4_front (g.volumeForm hdim o) _ _ _ (g.metricSharp hnd f)]; ring
    rw [h1, h2]; ring
  rw [hrew, g.sum_volumeForm_three_contraction hg hnd
    (by simp [hdim] : Module.finrank ℝ V = 1 + 3) o b ![g.metricSharp hnd f] ![u]]
  simp [Matrix.det_unique, g.apply_metricSharp_apply hnd f u]

private lemma two_contraction_eps (b : Module.Basis (Fin 4) ℝ V) (ε : Fin 4 → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (x₁ x₂ y₁ y₂ : V) :
    (∑ j, ∑ k, ε j * ε k * g.volumeForm hdim o ![x₁, x₂, b j, b k] *
        g.volumeForm hdim o ![y₁, y₂, b j, b k]) =
      2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
        (g x₁ y₁ * g x₂ y₂ - g x₁ y₂ * g x₂ y₁) := by
  have hsum :
      (∑ j, ∑ k, ε j * ε k * g.volumeForm hdim o ![x₁, x₂, b j, b k] *
          g.volumeForm hdim o ![y₁, y₂, b j, b k]) =
        ∑ j, ∑ k, g.volumeForm hdim o
            (Fin.cons (g.dualBasis hnd b j) (Fin.cons (g.dualBasis hnd b k) ![x₁, x₂])) *
          g.volumeForm hdim o (Fin.cons (b j) (Fin.cons (b k) ![y₁, y₂])) := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have heq1 : Fin.cons (g.dualBasis hnd b j) (Fin.cons (g.dualBasis hnd b k) ![x₁, x₂]) =
        ![ε j • b j, ε k • b k, x₁, x₂] := by
      ext t; fin_cases t <;> simp [dualBasis_eq_pseudo g hnd b ε hε hb]
    have heq2 : Fin.cons (b j) (Fin.cons (b k) ![y₁, y₂]) = ![b j, b k, y₁, y₂] := by
      ext t; fin_cases t <;> rfl
    rw [heq1, heq2, alt4_smul0, alt4_smul1,
      alt4_swap01_23 (g.volumeForm hdim o) x₁ x₂ (b j) (b k),
      alt4_swap01_23 (g.volumeForm hdim o) y₁ y₂ (b j) (b k)]; ring
  rw [hsum, g.sum_volumeForm_two_contraction hg hnd
    (by simp [hdim] : Module.finrank ℝ V = 2 + 2) o b ![x₁, x₂] ![y₁, y₂], Matrix.det_fin_two]
  rfl

/-- Axial pseudo-trace of `parityDual1 N` equals `2 (-1)^s • (trace3 N - trace2 N)`. -/
theorem axialTrace_parityDual1 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    axialTrace g hnd hdim o (parityDual1 g hnd hdim o N) =
      (2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap) • (trace3 g hnd N - trace2 g hnd N) := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext u; rw [axialTrace_eq_sum_pseudoOrthonormal g hnd hdim o _ b ε hε hb]
  have hstep :
      (∑ i, ∑ j, ∑ k, ε i * ε j * ε k * g.volumeForm hdim o ![u, b i, b j, b k] *
          parityDual1 g hnd hdim o N (b i) (b j) (b k)) =
        2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
          ((∑ p, ∑ q, ∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
              (g u (b p) * g (b i) (b q))) -
           (∑ q, ∑ p, ∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
              (g u (b q) * g (b i) (b p)))) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    calc ∑ i, ∑ j, ∑ k, ε i * ε j * ε k * g.volumeForm hdim o ![u, b i, b j, b k] *
            parityDual1 g hnd hdim o N (b i) (b j) (b k)
        = ∑ i, ∑ p, ∑ q, ε i * ε p * ε q * N (b p) (b q) (b i) *
            (2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
              (g u (b p) * g (b i) (b q) - g u (b q) * g (b i) (b p))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [parityDual1_eq_sum_pseudoOrthonormal g hnd hdim o N b ε hε hb, Finset.mul_sum]
            rw [sum4_swap_12_34]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← two_contraction_eps hnd hg hdim o b ε hε hb u (b i) (b p) (b q), Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm.trans ?_
              exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
            · rw [Finset.sum_comm]
              calc ∑ p, ∑ i, ∑ q, _ = ∑ p, ∑ q, ∑ i, _ :=
                    Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
                _ = ∑ q, ∑ p, ∑ i, _ := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦
                    Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : (∑ p, ∑ q, ∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
      (g u (b p) * g (b i) (b q))) = trace3 g hnd N u := by
    calc ∑ p, ∑ q, ∑ i, _ = ∑ p, ε p * g u (b p) * ∑ q, ε q *
          ∑ i, ε i * g (b i) (b q) * N (b p) (b q) (b i) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ p, ε p * trace3 g hnd N (b p) * g u (b p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hq : (∑ q, ε q * ∑ i, ε i * g (b i) (b q) * N (b p) (b q) (b i)) =
              trace3 g hnd N (b p) := by
            simp_rw [sum_pseudo_mul_eq g b ε hε hb]
            exact (trace3_eq_sum_pseudoOrthonormal g hnd N b ε hε hb (b p)).symm
          rw [hq]; ring
      _ = trace3 g hnd N u := sum_pseudoOrthonormal_dual g b ε hε hb (trace3 g hnd N) u
  have h2 : (∑ q, ∑ p, ∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
      (g u (b q) * g (b i) (b p))) = trace2 g hnd N u := by
    calc ∑ q, ∑ p, ∑ i, _ = ∑ q, ε q * g u (b q) * ∑ p, ε p *
          ∑ i, ε i * g (b i) (b p) * N (b p) (b q) (b i) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ q, ε q * trace2 g hnd N (b q) * g u (b q) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hp : (∑ p, ε p * ∑ i, ε i * g (b i) (b p) * N (b p) (b q) (b i)) =
              trace2 g hnd N (b q) := by
            simp_rw [sum_pseudo_mul_eq g b ε hε hb]
            exact (trace2_eq_sum_pseudoOrthonormal g hnd N b ε hε hb (b q)).symm
          rw [hp]; ring
      _ = trace2 g hnd N u := sum_pseudoOrthonormal_dual g b ε hε hb (trace2 g hnd N) u
  rw [hstep, h1, h2]; simp

/-- Axial pseudo-trace of `parityDual2 N` equals `2 (-1)^s • (trace3 N - trace1 N)`. -/
theorem axialTrace_parityDual2 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    axialTrace g hnd hdim o (parityDual2 g hnd hdim o N) =
      (2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap) • (trace3 g hnd N - trace1 g hnd N) := by
  rw [parityDual2_def, LinearMap.comp_apply, axialTrace_parityDual1 hnd hg hdim o,
    trace3_perm3Op hnd hg, trace2_perm3Op hnd]

/-- Axial pseudo-trace of `parityDual3 N` equals `2 (-1)^s • (trace2 N - trace1 N)`. -/
theorem axialTrace_parityDual3 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    axialTrace g hnd hdim o (parityDual3 g hnd hdim o N) =
      (2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap) • (trace2 g hnd N - trace1 g hnd N) := by
  rw [parityDual3_def, LinearMap.comp_apply, axialTrace_parityDual1 hnd hg hdim o,
    trace3_perm1Op hnd hg, trace2_perm1Op hnd hg]

end Dim4Traces

end SymmTraces

end TraceIdentities

section TraceSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
  (hdim : Module.finrank ℝ V = 4) (o : Orientation ℝ V (Fin 4))

/-- Four-component contraction column `(N^{(1)}, N^{(2)}, N^{(3)}, M)` of a rank-$3$ tensor. -/
def traceVec (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Fin 4 → Module.Dual ℝ V :=
  ![trace1 g hnd N, trace2 g hnd N, trace3 g hnd N, axialTrace g hnd hdim o N]

@[simp, grind =] theorem traceVec_0 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    traceVec hnd hdim o N 0 = trace1 g hnd N := rfl
@[simp, grind =] theorem traceVec_1 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    traceVec hnd hdim o N 1 = trace2 g hnd N := rfl
@[simp, grind =] theorem traceVec_2 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    traceVec hnd hdim o N 2 = trace3 g hnd N := rfl
@[simp, grind =] theorem traceVec_3 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    traceVec hnd hdim o N 3 = axialTrace g hnd hdim o N := rfl

include hg in
private lemma trace1_paritySum (bmat : Fin 3 → Fin 3 → ℝ) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (u : V) :
    trace1 g hnd (∑ i : Fin 3,
      (bmat i 0 • parityDualFin3 g hnd hdim o i N +
       bmat i 1 • perm1Op (parityDualFin3 g hnd hdim o i N) +
       bmat i 2 • perm2Op (parityDualFin3 g hnd hdim o i N))) u =
      (-bmat 0 0 + bmat 0 2 + bmat 1 0 - bmat 1 2 - bmat 2 0 + bmat 2 2) *
        axialTrace g hnd hdim o N u := by
  simp only [Fin.sum_univ_three, map_add, map_smul, trace1_perm1Op, trace1_perm2Op hnd hg,
    parityDualFin3_zero, parityDualFin3_one, parityDualFin3_two,
    trace1_parityDual1 hnd hg hdim o, trace1_parityDual2 hnd hg hdim o,
    trace1_parityDual3 hnd hg hdim o, trace2_parityDual1 hnd hg hdim o,
    trace2_parityDual2 hnd hg hdim o, trace2_parityDual3 hnd hg hdim o,
    trace3_parityDual1 hnd hg hdim o, trace3_parityDual2 hnd hg hdim o,
    trace3_parityDual3 hnd hg hdim o, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul, mul_zero, add_zero]
  ring

include hg in
private lemma trace2_paritySum (bmat : Fin 3 → Fin 3 → ℝ) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (u : V) :
    trace2 g hnd (∑ i : Fin 3,
      (bmat i 0 • parityDualFin3 g hnd hdim o i N +
       bmat i 1 • perm1Op (parityDualFin3 g hnd hdim o i N) +
       bmat i 2 • perm2Op (parityDualFin3 g hnd hdim o i N))) u =
      (bmat 0 0 - bmat 0 1 - bmat 1 0 + bmat 1 1 + bmat 2 0 - bmat 2 1) *
        axialTrace g hnd hdim o N u := by
  simp only [Fin.sum_univ_three, map_add, map_smul, trace2_perm1Op hnd hg,
    trace2_perm2Op hnd hg, parityDualFin3_zero, parityDualFin3_one, parityDualFin3_two,
    trace2_parityDual1 hnd hg hdim o, trace2_parityDual2 hnd hg hdim o,
    trace2_parityDual3 hnd hg hdim o, trace1_parityDual1 hnd hg hdim o,
    trace1_parityDual2 hnd hg hdim o, trace1_parityDual3 hnd hg hdim o,
    trace3_parityDual1 hnd hg hdim o, trace3_parityDual2 hnd hg hdim o,
    trace3_parityDual3 hnd hg hdim o, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul, mul_zero, add_zero]
  ring

include hg in
private lemma trace3_paritySum (bmat : Fin 3 → Fin 3 → ℝ) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (u : V) :
    trace3 g hnd (∑ i : Fin 3,
      (bmat i 0 • parityDualFin3 g hnd hdim o i N +
       bmat i 1 • perm1Op (parityDualFin3 g hnd hdim o i N) +
       bmat i 2 • perm2Op (parityDualFin3 g hnd hdim o i N))) u =
      (bmat 0 1 - bmat 0 2 - bmat 1 1 + bmat 1 2 + bmat 2 1 - bmat 2 2) *
        axialTrace g hnd hdim o N u := by
  simp only [Fin.sum_univ_three, map_add, map_smul, trace3_perm1Op hnd hg, trace3_perm2Op,
    parityDualFin3_zero, parityDualFin3_one, parityDualFin3_two,
    trace3_parityDual1 hnd hg hdim o, trace3_parityDual2 hnd hg hdim o,
    trace3_parityDual3 hnd hg hdim o, trace2_parityDual1 hnd hg hdim o,
    trace2_parityDual2 hnd hg hdim o, trace2_parityDual3 hnd hg hdim o,
    trace1_parityDual1 hnd hg hdim o, trace1_parityDual2 hnd hg hdim o,
    trace1_parityDual3 hnd hg hdim o, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, LinearMap.zero_apply, smul_eq_mul, mul_zero]
  ring

include hg in
private lemma trace1_linearTensorOp (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) :
    trace1 g hnd (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) u =
      (a 0 + a 5 + a₇ 0 + 4 * a₈ 0 + a₉ 0) * trace1 g hnd N u +
      (a 2 + a 3 + a₇ 1 + 4 * a₈ 1 + a₉ 1) * trace2 g hnd N u +
      (a 1 + a 4 + a₇ 2 + 4 * a₈ 2 + a₉ 2) * trace3 g hnd N u +
      (c 0 + 4 * c 1 + c 2 - bmat 0 0 + bmat 0 2 + bmat 1 0 - bmat 1 2 - bmat 2 0 + bmat 2 2) *
        axialTrace g hnd hdim o N u := by
  rw [linearTensorOp_eq]
  simp only [map_add, map_smul, LinearMap.add_apply]
  rw [trace1_paritySum hg hnd hdim o]
  simp only [map_add, map_smul, trace1_perm1Op, trace1_perm2Op hnd hg, trace1_perm3Op,
    trace1_perm4Op hnd hg, trace1_perm5Op hnd hg, trace1_covectorMetric1 hnd hg,
    trace1_covectorMetric2 hnd hdim, trace1_covectorMetric3 hnd hg,
    trace1_epsCovector hnd hg hdim o, Fin.sum_univ_three, traceFin3_zero, traceFin3_one,
    traceFin3_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    mul_zero, add_zero]
  ring

include hg in
private lemma trace2_linearTensorOp (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) :
    trace2 g hnd (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) u =
      (a 1 + a 3 + 4 * a₇ 0 + a₈ 0 + a₉ 0) * trace1 g hnd N u +
      (a 0 + a 4 + 4 * a₇ 1 + a₈ 1 + a₉ 1) * trace2 g hnd N u +
      (a 2 + a 5 + 4 * a₇ 2 + a₈ 2 + a₉ 2) * trace3 g hnd N u +
      (4 * c 0 + c 1 + c 2 + bmat 0 0 - bmat 0 1 - bmat 1 0 + bmat 1 1 + bmat 2 0 - bmat 2 1) *
        axialTrace g hnd hdim o N u := by
  rw [linearTensorOp_eq]
  simp only [map_add, map_smul, LinearMap.add_apply]
  rw [trace2_paritySum hg hnd hdim o]
  simp only [map_add, map_smul, trace2_perm1Op hnd hg, trace2_perm2Op hnd hg, trace2_perm3Op,
    trace2_perm4Op hnd hg, trace2_perm5Op, trace2_covectorMetric1 hnd hdim,
    trace2_covectorMetric2 hnd hg, trace2_covectorMetric3,
    trace2_epsCovector hnd hg hdim o, Fin.sum_univ_three, traceFin3_zero, traceFin3_one,
    traceFin3_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    mul_zero, add_zero]
  ring

include hg in
private lemma trace3_linearTensorOp (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) :
    trace3 g hnd (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) u =
      (a 2 + a 4 + a₇ 0 + a₈ 0 + 4 * a₉ 0) * trace1 g hnd N u +
      (a 1 + a 5 + a₇ 1 + a₈ 1 + 4 * a₉ 1) * trace2 g hnd N u +
      (a 0 + a 3 + a₇ 2 + a₈ 2 + 4 * a₉ 2) * trace3 g hnd N u +
      (c 0 + c 1 + 4 * c 2 + bmat 0 1 - bmat 0 2 - bmat 1 1 + bmat 1 2 + bmat 2 1 - bmat 2 2) *
        axialTrace g hnd hdim o N u := by
  rw [linearTensorOp_eq]
  simp only [map_add, map_smul, LinearMap.add_apply]
  rw [trace3_paritySum hg hnd hdim o]
  simp only [map_add, map_smul, trace3_perm1Op hnd hg, trace3_perm2Op,
    trace3_perm3Op hnd hg, trace3_perm4Op hnd hg, trace3_perm5Op, trace3_covectorMetric1,
    trace3_covectorMetric2 hnd hg, trace3_covectorMetric3 hnd hdim,
    trace3_epsCovector hnd hg hdim o, Fin.sum_univ_three, traceFin3_zero, traceFin3_one,
    traceFin3_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    mul_zero, add_zero]
  ring

include hg in
private lemma axialTrace_linearTensorOp (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) :
    axialTrace g hnd hdim o (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) u =
      let sgn : ℝ := (-1 : ℝ) ^ sigNeg g.toQuadraticMap;
      -2 * sgn * (bmat 1 0 + bmat 1 1 + bmat 1 2 + bmat 2 0 + bmat 2 1 + bmat 2 2 - 3 * b 0) *
          trace1 g hnd N u +
        -2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 - bmat 2 0 - bmat 2 1 - bmat 2 2 - 3 * b 1) *
          trace2 g hnd N u +
        2 * sgn * (bmat 0 0 + bmat 0 1 + bmat 0 2 + bmat 1 0 + bmat 1 1 + bmat 1 2 + 3 * b 2) *
          trace3 g hnd N u +
        (a 0 + a 1 + a 2 - a 3 - a 4 - a 5) * axialTrace g hnd hdim o N u := by
  rw [linearTensorOp_eq]
  simp only [map_add, map_smul, axialTrace_perm1Op hnd hg hdim o,
    axialTrace_perm2Op hnd hg hdim o, axialTrace_perm3Op hnd hg hdim o,
    axialTrace_perm4Op hnd hg hdim o, axialTrace_perm5Op hnd hg hdim o,
    axialTrace_covectorMetric1 hnd hg hdim o, axialTrace_covectorMetric2 hnd hg hdim o,
    axialTrace_covectorMetric3 hnd hg hdim o, axialTrace_epsCovector hnd hg hdim o,
    axialTrace_parityDual1 hnd hg hdim o, axialTrace_parityDual2 hnd hg hdim o,
    axialTrace_parityDual3 hnd hg hdim o, Fin.sum_univ_three, traceFin3_zero, traceFin3_one,
    traceFin3_two, parityDualFin3_zero, parityDualFin3_one, parityDualFin3_two,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, smul_eq_mul, mul_zero, add_zero]
  ring

include hg in
/-- The $4 \times 4$ trace matrix system `\Gamma X = Y` relating the contractions of `N` to those
of `linearTensorOp ... N`. -/
theorem traceMatrix_mulVec_traceVec (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) :
    (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c).mulVec
        (fun i ↦ traceVec hnd hdim o N i u) =
      fun i ↦ traceVec hnd hdim o (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) i u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i
  · simp [traceMatrix_apply, trace1_linearTensorOp hg hnd hdim o]
  · simp [traceMatrix_apply, trace2_linearTensorOp hg hnd hdim o]
  · simp [traceMatrix_apply, trace3_linearTensorOp hg hnd hdim o]
  · simp [traceMatrix_apply, axialTrace_linearTensorOp hg hnd hdim o]

include hg in
/-- Trace elimination formula: when `det(\Gamma) \neq 0` and `linearTensorOp ... N = B`, every
contraction `traceVec N i` is expressed linearly via `\Gamma⁻¹` in terms of `traceVec B`. -/
theorem traceVec_eq_inv_mulVec (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    {N B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (heq : linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N = B) (i : Fin 4) (u : V) :
    traceVec hnd hdim o N i u =
      ∑ j : Fin 4,
        (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
          a a₇ a₈ a₉ bmat b c)⁻¹ i j * traceVec hnd hdim o B j u := by
  let Γ := traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c
  have hmul : Γ.mulVec (fun k ↦ traceVec hnd hdim o N k u) =
      fun k ↦ traceVec hnd hdim o B k u := by
    rw [← heq]; exact traceMatrix_mulVec_traceVec hg hnd hdim o a a₇ a₈ a₉ bmat b c N u
  have hinv := congrArg (fun x ↦ Γ⁻¹.mulVec x i) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Γ (isUnit_iff_ne_zero.2 hGamma),
    Matrix.one_mulVec] at hinv
  exact hinv

end TraceSystem

section DoubleLeviCivita

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {g : LinearMap.BilinForm ℝ V} (hnd : g.Nondegenerate)
  (hdim : Module.finrank ℝ V = 4) (o : Orientation ℝ V (Fin 4))

/-- Double Levi-Civita contraction operator `T ↦ ((u, v, w) ↦ ε^{αμ}_{uv} T_{αμw})` as an
`ℝ`-linear endomorphism of rank-$3$ covariant tensors. -/
def epsContract₁₂ : (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  perm1Op.comp (parityDual1 g hnd hdim o)

/-- Definitional unfolding of `Papers.arxiv_2112_07975.epsContract₁₂`. -/
theorem epsContract₁₂_def :
    epsContract₁₂ hnd hdim o = perm1Op.comp (parityDual1 g hnd hdim o) :=
  rfl

/-- Dual-basis sum expansion of `epsContract₁₂`. -/
theorem epsContract₁₂_eq_sum_dualBasis (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (u v w : V) :
    epsContract₁₂ hnd hdim o T u v w =
      ∑ i : ι, ∑ j : ι,
        g.volumeForm hdim o ![b i, b j, u, v] *
          T (g.dualBasis hnd b i) (g.dualBasis hnd b j) w := by
  simp only [epsContract₁₂, LinearMap.comp_apply, perm1Op_apply,
    parityDual1_eq_sum_dualBasis g hnd hdim o T b w u v]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Pseudo-orthonormal basis expansion of `epsContract₁₂`. -/
theorem epsContract₁₂_eq_sum_pseudoOrthonormal (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (u v w : V) :
    epsContract₁₂ hnd hdim o T u v w =
      ∑ i : ι, ∑ j : ι,
        ε i * ε j * g.volumeForm hdim o ![b i, b j, u, v] * T (b i) (b j) w := by
  simp only [epsContract₁₂, LinearMap.comp_apply, perm1Op_apply,
    parityDual1_eq_sum_pseudoOrthonormal g hnd hdim o T b ε hε hb w u v]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Antisymmetry of `epsContract₁₂` in its first two arguments. -/
theorem epsContract₁₂_swap (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    epsContract₁₂ hnd hdim o T u v w = -epsContract₁₂ hnd hdim o T v u w :=
  parityDual1_swap g hnd hdim o T w u v

theorem epsContract₁₂_id (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    epsContract₁₂ hnd hdim o N = perm1Op (parityDual1 g hnd hdim o N) := rfl

@[simp] theorem epsContract₁₂_perm1Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    epsContract₁₂ hnd hdim o (perm1Op N) = perm1Op (parityDual3 g hnd hdim o N) := rfl

private lemma epsContract₁₂_swap_dual (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    (∑ i, ∑ j, g.volumeForm hdim o ![Module.finBasis ℝ V i, Module.finBasis ℝ V j, u, v] *
        N (g.dualBasis hnd (Module.finBasis ℝ V) j)
          (g.dualBasis hnd (Module.finBasis ℝ V) i) w) =
      -(∑ i, ∑ j, N (g.dualBasis hnd (Module.finBasis ℝ V) i)
          (g.dualBasis hnd (Module.finBasis ℝ V) j) w *
        g.volumeForm hdim o ![Module.finBasis ℝ V i, Module.finBasis ℝ V j, u, v]) := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [alt4_swap01 (g.volumeForm hdim o) (Module.finBasis ℝ V j) (Module.finBasis ℝ V i) u v]
  ring

@[simp] theorem epsContract₁₂_perm2Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    epsContract₁₂ hnd hdim o (perm2Op N) = -perm1Op (parityDual2 g hnd hdim o N) := by
  ext u v w
  rw [epsContract₁₂_eq_sum_dualBasis hnd hdim o _ (Module.finBasis ℝ V)]
  simp only [LinearMap.neg_apply, perm1Op_apply,
    parityDual2_eq_sum_dualBasis g hnd hdim o N (Module.finBasis ℝ V), perm2Op_apply]
  exact epsContract₁₂_swap_dual hnd hdim o (perm3Op N) u v w

@[simp] theorem epsContract₁₂_perm3Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    epsContract₁₂ hnd hdim o (perm3Op N) = perm1Op (parityDual2 g hnd hdim o N) := rfl

@[simp] theorem epsContract₁₂_perm4Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    epsContract₁₂ hnd hdim o (perm4Op N) = -perm1Op (parityDual3 g hnd hdim o N) := by
  ext u v w
  rw [epsContract₁₂_eq_sum_dualBasis hnd hdim o _ (Module.finBasis ℝ V)]
  simp only [LinearMap.neg_apply, perm1Op_apply,
    parityDual3_eq_sum_dualBasis g hnd hdim o N (Module.finBasis ℝ V), perm4Op_apply]
  exact epsContract₁₂_swap_dual hnd hdim o (perm1Op N) u v w

@[simp] theorem epsContract₁₂_perm5Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    epsContract₁₂ hnd hdim o (perm5Op N) = -perm1Op (parityDual1 g hnd hdim o N) := by
  ext u v w
  rw [epsContract₁₂_eq_sum_dualBasis hnd hdim o _ (Module.finBasis ℝ V)]
  simp only [LinearMap.neg_apply, perm1Op_apply,
    parityDual1_eq_sum_dualBasis g hnd hdim o N (Module.finBasis ℝ V), perm5Op_apply]
  exact epsContract₁₂_swap_dual hnd hdim o N u v w

section DoubleLeviCivitaSymm

variable (hg : g.IsSymm)
include hg

/-- For any rank-$3$ tensor `S` antisymmetric in its last two slots,
`ε^{αμ}_{βγ} S_{μνα} = ε^{αμ}_{βγ} S_{αμν}`. -/
theorem epsContract₁₂_perm2Op_of_skew (S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hskew : ∀ w u v : V, S w u v = -S w v u) :
    epsContract₁₂ hnd hdim o (perm2Op S) = epsContract₁₂ hnd hdim o S := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  ext β γ ν
  rw [epsContract₁₂_eq_sum_pseudoOrthonormal hnd hdim o _ b ε hε hb,
    epsContract₁₂_eq_sum_pseudoOrthonormal hnd hdim o S b ε hε hb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [perm2Op_apply, hskew (b i) ν (b j)]
  rw [alt4_swap01 (g.volumeForm hdim o) (b j) (b i) β γ]; ring

/-- Double Levi-Civita cyclic invariance for each parity-odd dualization `M^{(k)}`. -/
theorem epsContract₁₂_perm2Op_parityDualFin3 (k : Fin 3)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    epsContract₁₂ hnd hdim o (perm2Op (parityDualFin3 g hnd hdim o k N)) =
      epsContract₁₂ hnd hdim o (parityDualFin3 g hnd hdim o k N) := by
  refine epsContract₁₂_perm2Op_of_skew hnd hdim o hg _ fun w u v ↦ ?_
  fin_cases k
  · exact parityDual1_swap g hnd hdim o N w u v
  · exact parityDual2_swap g hnd hdim o N w u v
  · exact parityDual3_swap g hnd hdim o N w u v

include hnd in
private lemma one_contraction_eps (b : Module.Basis (Fin 4) ℝ V) (ε : Fin 4 → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (i p q : Fin 4) (β γ ν : V) :
    (∑ j, ε j * g.volumeForm hdim o ![b i, b j, β, γ] *
        g.volumeForm hdim o ![b p, b q, b j, ν]) =
      (-1 : ℝ) ^ (sigNeg g.toQuadraticMap + 1) *
        (Matrix.of fun r s : Fin 3 ↦ g (![b p, b q, ν] r) (![b i, β, γ] s)).det := by
  have hsum :
      (∑ j, ε j * g.volumeForm hdim o ![b i, b j, β, γ] *
          g.volumeForm hdim o ![b p, b q, b j, ν]) =
        -(∑ j, g.volumeForm hdim o (Fin.cons (g.dualBasis hnd b j) ![b p, b q, ν]) *
          g.volumeForm hdim o (Fin.cons (b j) ![b i, β, γ])) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq1 : Fin.cons (g.dualBasis hnd b j) ![b p, b q, ν] = ![ε j • b j, b p, b q, ν] := by
      ext t; fin_cases t <;> simp [dualBasis_eq_pseudo g hnd b ε hε hb]
    have heq2 : Fin.cons (b j) ![b i, β, γ] = ![b j, b i, β, γ] := by ext t; fin_cases t <;> rfl
    rw [heq1, heq2, alt4_smul0, alt4_move2_to_0 (g.volumeForm hdim o) (b p) (b q) (b j) ν,
      alt4_swap01 (g.volumeForm hdim o) (b i) (b j) β γ]; ring
  rw [hsum, g.sum_volumeForm_one_contraction hg hnd
    (by simp [hdim] : Module.finrank ℝ V = 3 + 1) o b ![b p, b q, ν] ![b i, β, γ], pow_succ]
  ring

private lemma eps_parity1_f1 (b : Module.Basis (Fin 4) ℝ V) (ε : Fin 4 → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β γ ν : V) :
    (∑ p, ∑ q, ∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
        (g (b p) (b i) * (g (b q) β * g ν γ - g (b q) γ * g ν β))) =
      trace2 g hnd N β * g γ ν - trace2 g hnd N γ * g β ν := by
  have hi (p q : Fin 4) :
      (∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
        (g (b p) (b i) * (g (b q) β * g ν γ - g (b q) γ * g ν β))) =
        (ε q * g β (b q) * g γ ν - ε q * g γ (b q) * g β ν) * (ε p * N (b p) (b q) (b p)) := by
    have h0 :
        (∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
          (g (b p) (b i) * (g (b q) β * g ν γ - g (b q) γ * g ν β))) =
          ε q * (g (b q) β * g ν γ - g (b q) γ * g ν β) *
            (ε p * ∑ i, ε i * g (b p) (b i) * N (b p) (b q) (b i)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h0]; simp_rw [hg.eq (b p)]
    rw [sum_pseudo_mul_eq g b ε hε hb p, hg.eq (b q) β, hg.eq (b q) γ, hg.eq ν γ, hg.eq ν β]
    ring
  simp_rw [hi]; rw [Finset.sum_comm]
  calc ∑ q, ∑ p, (ε q * g β (b q) * g γ ν - ε q * g γ (b q) * g β ν) *
          (ε p * N (b p) (b q) (b p))
      = ∑ q, (ε q * g β (b q) * g γ ν - ε q * g γ (b q) * g β ν) * trace2 g hnd N (b q) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← Finset.mul_sum, trace2_eq_sum_pseudoOrthonormal g hnd N b ε hε hb]
    _ = (∑ q, ε q * trace2 g hnd N (b q) * g β (b q)) * g γ ν -
        (∑ q, ε q * trace2 g hnd N (b q) * g γ (b q)) * g β ν := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1 <;> exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ = _ := by simp_rw [sum_pseudoOrthonormal_dual g b ε hε hb]

private lemma eps_parity1_f2 (b : Module.Basis (Fin 4) ℝ V) (ε : Fin 4 → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β γ ν : V) :
    (∑ p, ∑ q, ∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
        (g (b q) (b i) * (g (b p) β * g ν γ - g (b p) γ * g ν β))) =
      trace3 g hnd N β * g γ ν - trace3 g hnd N γ * g β ν := by
  have hi (p q : Fin 4) :
      (∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
        (g (b q) (b i) * (g (b p) β * g ν γ - g (b p) γ * g ν β))) =
        (ε p * g β (b p) * g γ ν - ε p * g γ (b p) * g β ν) * (ε q * N (b p) (b q) (b q)) := by
    have h0 :
        (∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
          (g (b q) (b i) * (g (b p) β * g ν γ - g (b p) γ * g ν β))) =
          ε p * (g (b p) β * g ν γ - g (b p) γ * g ν β) *
            (ε q * ∑ i, ε i * g (b q) (b i) * N (b p) (b q) (b i)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h0]; simp_rw [hg.eq (b q)]
    rw [sum_pseudo_mul_eq g b ε hε hb q, hg.eq (b p) β, hg.eq (b p) γ, hg.eq ν γ, hg.eq ν β]
    ring
  simp_rw [hi]
  calc ∑ p, ∑ q, (ε p * g β (b p) * g γ ν - ε p * g γ (b p) * g β ν) *
          (ε q * N (b p) (b q) (b q))
      = ∑ p, (ε p * g β (b p) * g γ ν - ε p * g γ (b p) * g β ν) * trace3 g hnd N (b p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.mul_sum, trace3_eq_sum_pseudoOrthonormal g hnd N b ε hε hb]
    _ = (∑ p, ε p * trace3 g hnd N (b p) * g β (b p)) * g γ ν -
        (∑ p, ε p * trace3 g hnd N (b p) * g γ (b p)) * g β ν := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ = _ := by simp_rw [sum_pseudoOrthonormal_dual g b ε hε hb]

omit [FiniteDimensional ℝ V] in
private lemma eps_parity1_f3 (b : Module.Basis (Fin 4) ℝ V) (ε : Fin 4 → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β γ ν : V) :
    (∑ p, ∑ q, ∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
        (g ν (b i) * (g (b p) β * g (b q) γ - g (b p) γ * g (b q) β))) =
      N β γ ν - N γ β ν := by
  have hi (p q : Fin 4) :
      (∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
        (g ν (b i) * (g (b p) β * g (b q) γ - g (b p) γ * g (b q) β))) =
        (ε p * g β (b p) * (ε q * g γ (b q)) - ε p * g γ (b p) * (ε q * g β (b q))) *
          N (b p) (b q) ν := by
    have h0 :
        (∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
          (g ν (b i) * (g (b p) β * g (b q) γ - g (b p) γ * g (b q) β))) =
          (ε p * g (b p) β * (ε q * g (b q) γ) - ε p * g (b p) γ * (ε q * g (b q) β)) *
            ∑ i, ε i * g ν (b i) * N (b p) (b q) (b i) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h0, sum_rank3_pseudo3 g b ε hε hb N (b p) (b q) ν,
      hg.eq (b p) β, hg.eq (b q) γ, hg.eq (b p) γ, hg.eq (b q) β]
  simp_rw [hi, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · calc ∑ p, ∑ q, ε p * g β (b p) * (ε q * g γ (b q)) * N (b p) (b q) ν
        = ∑ p, ε p * g β (b p) * ∑ q, ε q * g γ (b q) * N (b p) (b q) ν := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = N β γ ν := by
            simp_rw [sum_rank3_pseudo2 g b ε hε hb N _ γ ν, sum_rank3_pseudo1 g b ε hε hb]
  · calc ∑ p, ∑ q, ε p * g γ (b p) * (ε q * g β (b q)) * N (b p) (b q) ν
        = ∑ p, ε p * g γ (b p) * ∑ q, ε q * g β (b q) * N (b p) (b q) ν := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = N γ β ν := by
            simp_rw [sum_rank3_pseudo2 g b ε hε hb N _ β ν, sum_rank3_pseudo1 g b ε hε hb]

/-- Double Levi-Civita contraction of `M^{(1)}`:
`ε^{αμ}_{βγ} M^{(1)}_{αμν} = (-1)^{s+1} ((N^{(2)}_β - N^{(3)}_β) g_{γν}
  - (N^{(2)}_γ - N^{(3)}_γ) g_{βν} + (N_{βγν} - N_{γβν}))`. -/
theorem epsContract₁₂_parityDual1 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β γ ν : V) :
    epsContract₁₂ hnd hdim o (parityDual1 g hnd hdim o N) β γ ν =
      (-1 : ℝ) ^ (sigNeg g.toQuadraticMap + 1) *
        ((trace2 g hnd N β - trace3 g hnd N β) * g γ ν -
         (trace2 g hnd N γ - trace3 g hnd N γ) * g β ν +
         (N β γ ν - N γ β ν)) := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  rw [epsContract₁₂_eq_sum_pseudoOrthonormal hnd hdim o _ b ε hε hb]
  have hfold :
      (∑ i, ∑ j, ε i * ε j * g.volumeForm hdim o ![b i, b j, β, γ] *
          parityDual1 g hnd hdim o N (b i) (b j) ν) =
        (-1 : ℝ) ^ (sigNeg g.toQuadraticMap + 1) *
          ∑ p, ∑ q, ∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
            (Matrix.of fun r s : Fin 3 ↦ g (![b p, b q, ν] r) (![b i, β, γ] s)).det := by
    calc ∑ i, ∑ j, ε i * ε j * g.volumeForm hdim o ![b i, b j, β, γ] *
            parityDual1 g hnd hdim o N (b i) (b j) ν
        = ∑ i, ∑ p, ∑ q, ε i * ε p * ε q * N (b p) (b q) (b i) *
            (∑ j, ε j * g.volumeForm hdim o ![b i, b j, β, γ] *
              g.volumeForm hdim o ![b p, b q, b j, ν]) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [parityDual1_eq_sum_pseudoOrthonormal g hnd hdim o N b ε hε hb, Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
            simp_rw [one_contraction_eps hnd hdim o hg b ε hε hb, Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdet :
      (∑ p, ∑ q, ∑ i, ε i * ε p * ε q * N (b p) (b q) (b i) *
          (Matrix.of fun r s : Fin 3 ↦ g (![b p, b q, ν] r) (![b i, β, γ] s)).det) =
        (trace2 g hnd N β * g γ ν - trace2 g hnd N γ * g β ν) -
        (trace3 g hnd N β * g γ ν - trace3 g hnd N γ * g β ν) +
        (N β γ ν - N γ β ν) := by
    rw [← eps_parity1_f1 hnd hg b ε hε hb N β γ ν,
      ← eps_parity1_f2 hnd hg b ε hε hb N β γ ν,
      ← eps_parity1_f3 hg b ε hε hb N β γ ν]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [hfold, hdet]; congr 1; ring

/-- Double Levi-Civita contraction of `M^{(2)}`:
`ε^{αμ}_{βγ} M^{(2)}_{αμν} = (-1)^{s+1} ((N^{(1)}_β - N^{(3)}_β) g_{γν}
  - (N^{(1)}_γ - N^{(3)}_γ) g_{βν} + (N_{βνγ} - N_{γνβ}))`. -/
theorem epsContract₁₂_parityDual2 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β γ ν : V) :
    epsContract₁₂ hnd hdim o (parityDual2 g hnd hdim o N) β γ ν =
      (-1 : ℝ) ^ (sigNeg g.toQuadraticMap + 1) *
        ((trace1 g hnd N β - trace3 g hnd N β) * g γ ν -
         (trace1 g hnd N γ - trace3 g hnd N γ) * g β ν +
         (N β ν γ - N γ ν β)) := by
  rw [parityDual2_def, LinearMap.comp_apply,
    epsContract₁₂_parityDual1 hnd hdim o hg (perm3Op N) β γ ν,
    trace2_perm3Op, trace3_perm3Op hnd hg]
  rfl

/-- Double Levi-Civita contraction of `M^{(3)}`:
`ε^{αμ}_{βγ} M^{(3)}_{αμν} = (-1)^{s+1} ((N^{(1)}_β - N^{(2)}_β) g_{γν}
  - (N^{(1)}_γ - N^{(2)}_γ) g_{βν} + (N_{νβγ} - N_{νγβ}))`. -/
theorem epsContract₁₂_parityDual3 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β γ ν : V) :
    epsContract₁₂ hnd hdim o (parityDual3 g hnd hdim o N) β γ ν =
      (-1 : ℝ) ^ (sigNeg g.toQuadraticMap + 1) *
        ((trace1 g hnd N β - trace2 g hnd N β) * g γ ν -
         (trace1 g hnd N γ - trace2 g hnd N γ) * g β ν +
         (N ν β γ - N ν γ β)) := by
  rw [parityDual3_def, LinearMap.comp_apply,
    epsContract₁₂_parityDual1 hnd hdim o hg (perm1Op N) β γ ν,
    trace2_perm1Op hnd hg, trace3_perm1Op hnd hg]
  rfl

/-- Double Levi-Civita contraction of cyclically shifted `M^{(1)}`:
`ε^{αμ}_{βγ} M^{(1)}_{ναμ} = 2 (-1)^s (N_{βγν} - N_{γβν})`. -/
theorem epsContract₁₂_perm1Op_parityDual1 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β γ ν : V) :
    epsContract₁₂ hnd hdim o (perm1Op (parityDual1 g hnd hdim o N)) β γ ν =
      2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap * (N β γ ν - N γ β ν) := by
  obtain ⟨b, ε, _, hε, hb, _⟩ :=
    g.exists_pseudoOrthonormalBasis_orientation_eq hg hnd (by norm_num) hdim o
  rw [epsContract₁₂_eq_sum_pseudoOrthonormal hnd hdim o _ b ε hε hb]
  calc ∑ i, ∑ j, ε i * ε j * g.volumeForm hdim o ![b i, b j, β, γ] *
          parityDual1 g hnd hdim o N ν (b i) (b j)
      = ∑ p, ∑ q, ε p * ε q * N (b p) (b q) ν *
          (∑ i, ∑ j, ε i * ε j * g.volumeForm hdim o ![b p, b q, b i, b j] *
            g.volumeForm hdim o ![β, γ, b i, b j]) := by
          simp_rw [parityDual1_eq_sum_pseudoOrthonormal g hnd hdim o N b ε hε hb, Finset.mul_sum]
          rw [sum4_swap_12_34]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [alt4_swap01_23 (g.volumeForm hdim o) (b i) (b j) β γ]; ring
    _ = 2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap *
          (∑ p, ε p * g β (b p) * (∑ q, ε q * g γ (b q) * N (b p) (b q) ν) -
           ∑ p, ε p * g γ (b p) * (∑ q, ε q * g β (b q) * N (b p) (b q) ν)) := by
          simp_rw [two_contraction_eps hnd hg hdim o b ε hε hb, mul_sub, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hg.eq (b p) β, hg.eq (b q) γ, hg.eq (b p) γ, hg.eq (b q) β]; ring
    _ = _ := by
          simp_rw [sum_rank3_pseudo2 g b ε hε hb N _ γ ν,
            sum_rank3_pseudo2 g b ε hε hb N _ β ν,
            sum_rank3_pseudo1 g b ε hε hb N β γ ν,
            sum_rank3_pseudo1 g b ε hε hb N γ β ν]

/-- Double Levi-Civita contraction of cyclically shifted `M^{(2)}`:
`ε^{αμ}_{βγ} M^{(2)}_{ναμ} = 2 (-1)^s (N_{βνγ} - N_{γνβ})`. -/
theorem epsContract₁₂_perm1Op_parityDual2 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β γ ν : V) :
    epsContract₁₂ hnd hdim o (perm1Op (parityDual2 g hnd hdim o N)) β γ ν =
      2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap * (N β ν γ - N γ ν β) :=
  epsContract₁₂_perm1Op_parityDual1 hnd hdim o hg (perm3Op N) β γ ν

/-- Double Levi-Civita contraction of cyclically shifted `M^{(3)}`:
`ε^{αμ}_{βγ} M^{(3)}_{ναμ} = 2 (-1)^s (N_{νβγ} - N_{νγβ})`. -/
theorem epsContract₁₂_perm1Op_parityDual3 (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (β γ ν : V) :
    epsContract₁₂ hnd hdim o (perm1Op (parityDual3 g hnd hdim o N)) β γ ν =
      2 * (-1 : ℝ) ^ sigNeg g.toQuadraticMap * (N ν β γ - N ν γ β) :=
  epsContract₁₂_perm1Op_parityDual1 hnd hdim o hg (perm1Op N) β γ ν

end DoubleLeviCivitaSymm

end DoubleLeviCivita

end

end Papers.arxiv_2112_07975
