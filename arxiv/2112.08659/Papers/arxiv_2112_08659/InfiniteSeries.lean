module

public import Papers.arxiv_2112_08659.Propelinear
public import Papers.arxiv_2112_08659.Rank

/-!
# Direct Products of Regular Affine Subgroups and Infinite Series of Propelinear Perfect Codes

This module formalizes Section 5 and Section 6 of Ivan Mogilnykh, *"q-ary propelinear perfect
codes from the regular subgroups of the GA(r,q) and their ranks"*, `arXiv:2112.08659v1` (2021;
CC0 1.0 public-domain dedication), under standard Lean axioms:

1. **Block-diagonal affine tensor product and direct product of regular subgroups**:
   `blockDiagGLHom` and `tensorAffineHom` embed $\mathrm{GL}(r_1, F) \times \mathrm{GL}(r_2, F)$
   and $\mathrm{GA}(r_1, F) \times \mathrm{GA}(r_2, F)$ block-diagonally into dimensions
   $r_1 + r_2$. For regular subgroups $G_1, G_2$ and automorphisms $T_1, T_2$,
   `tensorSubgroup G₁ G₂` ($G_1 \otimes G_2$) is regular (`isRegularSubgroup_tensorSubgroup`),
   `tensorAut T₁ T₂` ($T_1 \otimes T_2$) induces `iterPerm (hG₁.inducedPerm T₁)
   (hG₂.inducedPerm T₂)` (`inducedPerm_tensorAut`), and over a finite field $F$ the Mollard code
   $S_{\tau_1 \mid \tau_2}$ is propelinear (`inducedPerm_tensorAut_and_isPropelinear`,
   `isPropelinear_mollardCode_iterPerm`, `isPropelinear_mollardFinCode_iterPerm`).
   Coordinate-dimension congruence along `Fin r₁ ≃ Fin r₂` is given by `congrAffineEquiv`,
   `congrSubgroup`, and `congrAut`.
2. **Non-translation regular subgroup of $\mathrm{GA}(2, \mathbb{Z}_q)$ of distension $2$**: For
   $g = ((1, 0)^T, I_2)$ and $h = ((0, 1)^T, \binom{1\ 2}{0\ 1})$, we prove
   `commute_exampleG_exampleH` and $g^i h^j = ((i + j(j - 1), j)^T, \binom{1\ 2j}{0\ 1})$
   (`exampleG_pow_mul_exampleH_pow`, `exampleG_zpow_mul_exampleH_zpow`), refute the misprinted
   upper-right entry $2i$ for primes $q \ge 3$
   (`exampleG_pow_mul_exampleH_pow_linearMat_ne_two_mul_i`), show `exampleSubgroup q` is
   regular (`isRegularSubgroup_exampleSubgroup`), isomorphic to $\mathbb{Z}_q^2$
   (`exampleSubgroupMulEquiv`), and non-conjugate to `translationSubgroup 2 (ZMod q)`
   (`not_isConj_exampleSubgroup_translationSubgroup`), and prove `examplePerm q` has distension $2$
   (`distension_examplePerm`) and stacked parity-check rank $5$
   (`rank_fromRows_affineParityCheck_examplePerm`).
3. **Infinite series of $q$-ary propelinear $1$-perfect codes with prescribed ranks**: Iterating $i$
   copies of `(exampleSubgroup q, exampleAut q)` with `r - 2 * i` translation coordinates yields
   propelinear $1$-perfect $q$-ary Mollard codes of length $(q^{r + 1} - 1)/(q - 1)$ and rank
   $(q^{r + 1} - 1)/(q - 1) - r - 1 + 2i$ for every prime $q \ge 3$, $r \in \mathbb{N}$, and
   $0 \le i \le \lfloor r / 2 \rfloor$ (`exists_mollardCode_propelinear_perfect_of_rank`,
   `exists_mollardFinCode_propelinear_perfect_of_rank`, `exists_propelinear_perfect_code_of_rank`),
   existence of genuinely nonlinear propelinear $1$-perfect codes whenever $r \ge 2$
   (`codeSpan_mollardCode_ne_of_pos_distension`, `exists_nonlinear_propelinear_perfect_code`), and
   concrete ternary benchmarks of length $13$ (`ternary_length_thirteen_ranks_ten_and_twelve`) and
   length $121$ (`ternary_length_121_three_distinct_ranks`).

## Main declarations

* `Papers.arxiv_2112_08659.blockDiagGLHom`, `Papers.arxiv_2112_08659.tensorAffineHom`,
  `Papers.arxiv_2112_08659.tensorAffineHom_injective`,
  `Papers.arxiv_2112_08659.tensorSubgroup`,
  `Papers.arxiv_2112_08659.tensorSubgroupMulEquiv`,
  `Papers.arxiv_2112_08659.isRegularSubgroup_tensorSubgroup`,
  `Papers.arxiv_2112_08659.tensorAut`,
  `Papers.arxiv_2112_08659.inducedPerm_tensorAut`,
  `Papers.arxiv_2112_08659.isPropelinear_mollardCode_iterPerm`,
  `Papers.arxiv_2112_08659.inducedPerm_tensorAut_and_isPropelinear`,
  `Papers.arxiv_2112_08659.congrAffineEquiv`, `Papers.arxiv_2112_08659.congrSubgroup`,
  `Papers.arxiv_2112_08659.congrAut`, `Papers.arxiv_2112_08659.inducedPerm_congrAut`.
* `Papers.arxiv_2112_08659.vec2`, `Papers.arxiv_2112_08659.upperShearGL`,
  `Papers.arxiv_2112_08659.exampleG`, `Papers.arxiv_2112_08659.exampleH`,
  `Papers.arxiv_2112_08659.commute_exampleG_exampleH`, `Papers.arxiv_2112_08659.exampleElem`,
  `Papers.arxiv_2112_08659.exampleG_pow_mul_exampleH_pow`,
  `Papers.arxiv_2112_08659.exampleG_zpow_mul_exampleH_zpow`,
  `Papers.arxiv_2112_08659.exampleG_pow_mul_exampleH_pow_linearMat_ne_two_mul_i`,
  `Papers.arxiv_2112_08659.exampleSubgroup`,
  `Papers.arxiv_2112_08659.exampleSubgroupMulEquiv`,
  `Papers.arxiv_2112_08659.isRegularSubgroup_exampleSubgroup`,
  `Papers.arxiv_2112_08659.not_isConj_exampleSubgroup_translationSubgroup`,
  `Papers.arxiv_2112_08659.exampleAut`, `Papers.arxiv_2112_08659.examplePerm`,
  `Papers.arxiv_2112_08659.examplePerm_vec2_param`,
  `Papers.arxiv_2112_08659.examplePerm_vec2`,
  `Papers.arxiv_2112_08659.distension_examplePerm`,
  `Papers.arxiv_2112_08659.rank_fromRows_affineParityCheck_examplePerm`.
* `Papers.arxiv_2112_08659.iterExampleSubgroup`, `Papers.arxiv_2112_08659.iterExampleAut`,
  `Papers.arxiv_2112_08659.distension_iterExamplePerm`,
  `Papers.arxiv_2112_08659.seriesSubgroup`,
  `Papers.arxiv_2112_08659.seriesAut`, `Papers.arxiv_2112_08659.seriesPerm`,
  `Papers.arxiv_2112_08659.distension_seriesPerm`,
  `Papers.arxiv_2112_08659.codeSpan_mollardCode_ne_of_pos_distension`,
  `Papers.arxiv_2112_08659.exists_mollardCode_propelinear_perfect_of_rank`,
  `Papers.arxiv_2112_08659.exists_mollardFinCode_propelinear_perfect_of_rank`,
  `Papers.arxiv_2112_08659.exists_propelinear_perfect_code_of_rank`,
  `Papers.arxiv_2112_08659.exists_nonlinear_propelinear_perfect_code`,
  `Papers.arxiv_2112_08659.ternary_length_thirteen_ranks_ten_and_twelve`,
  `Papers.arxiv_2112_08659.ternary_length_121_three_distinct_ranks`.

## Source correspondence

* `main.tex` (Section 5, lines 352–387, Proposition 2
  ): `blockDiagGLHom`, `tensorAffineHom`, `tensorSubgroup`,
  `tensorSubgroupMulEquiv`, `isRegularSubgroup_tensorSubgroup`, `tensorAut`,
  `inducedPerm_tensorAut`, `isPropelinear_mollardCode_iterPerm`,
  `isPropelinear_mollardFinCode_iterPerm`, `inducedPerm_tensorAut_and_isPropelinear`.
* `main.tex` (Section 6, Example 1, lines 400–493,
  and ): `exampleG`, `exampleH`, `commute_exampleG_exampleH`, `exampleElem`,
  `exampleG_pow_mul_exampleH_pow`, `exampleH_pow_mul_exampleG_pow`, `exampleSubgroup`,
  `exampleSubgroupMulEquiv`, `isRegularSubgroup_exampleSubgroup`,
  `not_isConj_exampleSubgroup_translationSubgroup`, `exampleAut`, `exampleAut_pow`, `examplePerm`,
  `examplePerm_vec2_param`, `examplePerm_one_zero`, `examplePerm_zero_one`,
  `examplePerm_five_neg_two`, `examplePerm_two_two`, `distension_examplePerm`,
  `rank_fromRows_affineParityCheck_examplePerm`.
* `main.tex` (Section 6, Theorem 5, lines 494–507; Section 1,
  line 68): `iterExampleSubgroup`, `iterExampleAut`, `seriesSubgroup`, `seriesAut`, `seriesPerm`,
  `distension_seriesPerm`, `exists_mollardCode_propelinear_perfect_of_rank`,
  `exists_mollardFinCode_propelinear_perfect_of_rank`, `exists_propelinear_perfect_code_of_rank`,
  `exists_nonlinear_propelinear_perfect_code`, `ternary_length_thirteen_ranks_ten_and_twelve`,
  `ternary_length_121_three_distinct_ranks`.

## Formalization Notes

* In `main.tex` (`arXiv:2112.08659v1`, Section 6, Example 1,  on lines 416–426, and
  repeated on lines 438–448), the upper-right entry of the linear matrix of $g^i h^j$ is printed as
  $2i$ (and as $2j$ in $h^i g^j$ on line 445) instead of $2j$ (respectively $2i$): since $g$ has
  identity linear part and $h$ has linear part $\binom{1\ 2}{0\ 1}$, the linear part of $g^i h^j$
  equals $\binom{1\ 2j}{0\ 1}$ (`exampleG_pow_mul_exampleH_pow`), refuted at $(i, j) = (0, 1)$ for
  all primes $q \ge 3$ by `exampleG_pow_mul_exampleH_pow_linearMat_ne_two_mul_i`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_08659

open Finset Function Matrix

/-! ### 1. Block-diagonal affine tensor product and direct product `G₁ ⊗ G₂` -/

section TensorHom

private lemma append_eq_sumElim_comp {α : Type*} {r₁ r₂ : ℕ} (a : Fin r₁ → α) (b : Fin r₂ → α) :
    Fin.append a b = Sum.elim a b ∘ finSumFinEquiv.symm := by
  ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp

private lemma append_add {α : Type*} [Add α] {r₁ r₂ : ℕ} (a₁ a₂ : Fin r₁ → α)
    (b₁ b₂ : Fin r₂ → α) : Fin.append (a₁ + a₂) (b₁ + b₂) = Fin.append a₁ b₁ + Fin.append a₂ b₂ :=
  funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- Block-diagonal $(r_1 + r_2) \times (r_1 + r_2)$ matrix $\mathrm{diag}(A, B)$ obtained by
reindexing `Matrix.fromBlocks A 0 0 B` along `finSumFinEquiv`. -/
def blockDiagMat {F : Type*} [CommRing F] {r₁ r₂ : ℕ} (A : Matrix (Fin r₁) (Fin r₁) F)
    (B : Matrix (Fin r₂) (Fin r₂) F) : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) F :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem blockDiagMat_def {F : Type*} [CommRing F] {r₁ r₂ : ℕ} (A : Matrix (Fin r₁) (Fin r₁) F)
    (B : Matrix (Fin r₂) (Fin r₂) F) :
    blockDiagMat A B =
      (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

@[simp, grind =] theorem blockDiagMat_castAdd_castAdd {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin r₁) F) (B : Matrix (Fin r₂) (Fin r₂) F) (i j : Fin r₁) :
    blockDiagMat A B (Fin.castAdd r₂ i) (Fin.castAdd r₂ j) = A i j := by
  change (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = A i j; simp

@[simp, grind =] theorem blockDiagMat_natAdd_natAdd {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin r₁) F) (B : Matrix (Fin r₂) (Fin r₂) F) (i j : Fin r₂) :
    blockDiagMat A B (Fin.natAdd r₁ i) (Fin.natAdd r₁ j) = B i j := by
  change (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) = B i j; simp

@[simp] theorem blockDiagMat_one (F : Type*) [CommRing F] (r₁ r₂ : ℕ) :
    blockDiagMat (1 : Matrix (Fin r₁) (Fin r₁) F) (1 : Matrix (Fin r₂) (Fin r₂) F) = 1 := by
  rw [blockDiagMat_def, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Block-diagonal matrices multiply blockwise:
`blockDiagMat (A₁ * A₂) (B₁ * B₂) = blockDiagMat A₁ B₁ * blockDiagMat A₂ B₂`. -/
theorem blockDiagMat_mul {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (A₁ A₂ : Matrix (Fin r₁) (Fin r₁) F) (B₁ B₂ : Matrix (Fin r₂) (Fin r₂) F) :
    blockDiagMat (A₁ * A₂) (B₁ * B₂) = blockDiagMat A₁ B₁ * blockDiagMat A₂ B₂ := by
  rw [blockDiagMat_def, blockDiagMat_def, blockDiagMat_def, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]; simp

/-- Action of `blockDiagMat A B` on a concatenated vector `Fin.append a b`. -/
@[simp, grind =] theorem blockDiagMat_mulVec_append {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin r₁) F) (B : Matrix (Fin r₂) (Fin r₂) F)
    (a : Fin r₁ → F) (b : Fin r₂ → F) :
    blockDiagMat A B *ᵥ Fin.append a b = Fin.append (A *ᵥ a) (B *ᵥ b) := by
  rw [blockDiagMat_def, append_eq_sumElim_comp a b, append_eq_sumElim_comp (A *ᵥ a) (B *ᵥ b)]
  ext k; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  rw [← finSumFinEquiv.sum_comp]; simp only [Equiv.symm_apply_apply]
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;>
    simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct]

/-- Block-diagonal group homomorphism
$\mathrm{GL}(r_1, F) \times \mathrm{GL}(r_2, F) \to \mathrm{GL}(r_1 + r_2, F)$ sending
$(M_1, M_2)$ to $\mathrm{diag}(M_1, M_2)$. -/
def blockDiagGLHom (F : Type*) [CommRing F] (r₁ r₂ : ℕ) :
    Matrix.GeneralLinearGroup (Fin r₁) F × Matrix.GeneralLinearGroup (Fin r₂) F →*
      Matrix.GeneralLinearGroup (Fin (r₁ + r₂)) F where
  toFun p :=
    { val := blockDiagMat p.1.1 p.2.1, inv := blockDiagMat p.1⁻¹.1 p.2⁻¹.1
      val_inv := by rw [← blockDiagMat_mul]; simp
      inv_val := by rw [← blockDiagMat_mul]; simp }
  map_one' := Units.ext (blockDiagMat_one F r₁ r₂)
  map_mul' p q := Units.ext (blockDiagMat_mul p.1.1 q.1.1 p.2.1 q.2.1)

@[simp] theorem coe_blockDiagGLHom_apply {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (M₁ : Matrix.GeneralLinearGroup (Fin r₁) F) (M₂ : Matrix.GeneralLinearGroup (Fin r₂) F) :
    (blockDiagGLHom F r₁ r₂ (M₁, M₂) : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) F) =
      blockDiagMat M₁.1 M₂.1 := by rfl

/-- `blockDiagGLHom F r₁ r₂ (M₁, M₂)` acts componentwise on `Fin.append a b`. -/
theorem mulVec_blockDiagGLHom_append {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (M₁ : Matrix.GeneralLinearGroup (Fin r₁) F) (M₂ : Matrix.GeneralLinearGroup (Fin r₂) F)
    (a : Fin r₁ → F) (b : Fin r₂ → F) :
    (blockDiagGLHom F r₁ r₂ (M₁, M₂)).1 *ᵥ Fin.append a b = Fin.append (M₁.1 *ᵥ a) (M₂.1 *ᵥ b) :=
  blockDiagMat_mulVec_append M₁.1 M₂.1 a b

/-- `blockDiagGLHom F r₁ r₂` is injective over any commutative ring `F`. -/
theorem blockDiagGLHom_injective (F : Type*) [CommRing F] (r₁ r₂ : ℕ) :
    Function.Injective (blockDiagGLHom F r₁ r₂) := by
  rintro ⟨M₁, M₂⟩ ⟨N₁, N₂⟩ h
  have hmat : blockDiagMat M₁.1 M₂.1 = blockDiagMat N₁.1 N₂.1 := congrArg Units.val h
  refine Prod.ext (Units.ext (Matrix.ext fun i j ↦ ?_)) (Units.ext (Matrix.ext fun i j ↦ ?_))
  · simpa using congrArg (fun M ↦ M (Fin.castAdd r₂ i) (Fin.castAdd r₂ j)) hmat
  · simpa using congrArg (fun M ↦ M (Fin.natAdd r₁ i) (Fin.natAdd r₁ j)) hmat

/-- Direct-product affine group homomorphism
$\mathrm{GA}(r_1, F) \times \mathrm{GA}(r_2, F) \to \mathrm{GA}(r_1 + r_2, F)$ sending
$((a, M_1), (b, M_2))$ to $(a, M_1) \otimes (b, M_2) = (\binom{a}{b}, \mathrm{diag}(M_1, M_2))$. -/
def tensorAffineHom (F : Type*) [CommRing F] (r₁ r₂ : ℕ) :
    GeneralAffineGroup r₁ F × GeneralAffineGroup r₂ F →* GeneralAffineGroup (r₁ + r₂) F where
  toFun p :=
    ⟨Fin.append p.1.transVec p.2.transVec, blockDiagGLHom F r₁ r₂ (p.1.linearMat, p.2.linearMat)⟩
  map_one' := GeneralAffineGroup.ext (append_zero_zero r₁ r₂) (blockDiagGLHom F r₁ r₂).map_one
  map_mul' p q := GeneralAffineGroup.ext (by simp [append_add])
    ((blockDiagGLHom F r₁ r₂).map_mul (p.1.linearMat, p.2.linearMat) (q.1.linearMat, q.2.linearMat))

theorem tensorAffineHom_def (F : Type*) [CommRing F] (r₁ r₂ : ℕ)
    (g₁ : GeneralAffineGroup r₁ F) (g₂ : GeneralAffineGroup r₂ F) :
    tensorAffineHom F r₁ r₂ (g₁, g₂) = ⟨Fin.append g₁.transVec g₂.transVec,
      blockDiagGLHom F r₁ r₂ (g₁.linearMat, g₂.linearMat)⟩ := by rfl
@[simp, grind =] theorem tensorAffineHom_transVec {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (g₁ : GeneralAffineGroup r₁ F) (g₂ : GeneralAffineGroup r₂ F) :
    (tensorAffineHom F r₁ r₂ (g₁, g₂)).transVec = Fin.append g₁.transVec g₂.transVec := by rfl
@[simp, grind =] theorem tensorAffineHom_linearMat {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (g₁ : GeneralAffineGroup r₁ F) (g₂ : GeneralAffineGroup r₂ F) :
    (tensorAffineHom F r₁ r₂ (g₁, g₂)).linearMat =
      blockDiagGLHom F r₁ r₂ (g₁.linearMat, g₂.linearMat) := by rfl

/-- `tensorAffineHom F r₁ r₂ (g₁, g₂)` acts componentwise on `Fin.append x y`. -/
theorem tensorAffineHom_smul_append {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (g₁ : GeneralAffineGroup r₁ F) (g₂ : GeneralAffineGroup r₂ F)
    (x : Fin r₁ → F) (y : Fin r₂ → F) :
    tensorAffineHom F r₁ r₂ (g₁, g₂) • Fin.append x y = Fin.append (g₁ • x) (g₂ • y) := by
  rw [GeneralAffineGroup.smul_vec_eq, tensorAffineHom_transVec, tensorAffineHom_linearMat,
    mulVec_blockDiagGLHom_append, ← append_add]; rfl

/-- `tensorAffineHom F r₁ r₂` is injective over any commutative ring `F`. -/
theorem tensorAffineHom_injective (F : Type*) [CommRing F] (r₁ r₂ : ℕ) :
    Function.Injective (tensorAffineHom F r₁ r₂) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ h
  have hvec : (g₁.transVec, g₂.transVec) = (h₁.transVec, h₂.transVec) := by
    rw [← vecSplitEquiv_append F r₁ r₂ g₁.transVec g₂.transVec,
      ← vecSplitEquiv_append F r₁ r₂ h₁.transVec h₂.transVec,
      show Fin.append g₁.transVec g₂.transVec = Fin.append h₁.transVec h₂.transVec from
        congrArg GeneralAffineGroup.transVec h]
  have hlin := blockDiagGLHom_injective F r₁ r₂ (congrArg GeneralAffineGroup.linearMat h)
  exact Prod.ext (GeneralAffineGroup.ext (congrArg Prod.fst hvec) (congrArg Prod.fst hlin))
    (GeneralAffineGroup.ext (congrArg Prod.snd hvec) (congrArg Prod.snd hlin))

end TensorHom

section TensorSubgroup

variable {F : Type*} [CommRing F] {r₁ r₂ : ℕ}

/-- Direct product $G_1 \otimes G_2 \le \mathrm{GA}(r_1 + r_2, F)$ of subgroups
`G₁ ≤ GeneralAffineGroup r₁ F` and `G₂ ≤ GeneralAffineGroup r₂ F`. -/
def tensorSubgroup (G₁ : Subgroup (GeneralAffineGroup r₁ F))
    (G₂ : Subgroup (GeneralAffineGroup r₂ F)) : Subgroup (GeneralAffineGroup (r₁ + r₂) F) :=
  (G₁.prod G₂).map (tensorAffineHom F r₁ r₂)

theorem tensorSubgroup_def (G₁ : Subgroup (GeneralAffineGroup r₁ F))
    (G₂ : Subgroup (GeneralAffineGroup r₂ F)) :
    tensorSubgroup G₁ G₂ = (G₁.prod G₂).map (tensorAffineHom F r₁ r₂) := by rfl

@[simp, grind =] theorem mem_tensorSubgroup_iff {G₁ : Subgroup (GeneralAffineGroup r₁ F)}
    {G₂ : Subgroup (GeneralAffineGroup r₂ F)} {g : GeneralAffineGroup (r₁ + r₂) F} :
    g ∈ tensorSubgroup G₁ G₂ ↔
      ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, tensorAffineHom F r₁ r₂ (g₁, g₂) = g := by
  rw [tensorSubgroup_def, Subgroup.mem_map]
  exact ⟨fun ⟨⟨g₁, g₂⟩, ⟨hg₁, hg₂⟩, hg⟩ ↦ ⟨g₁, hg₁, g₂, hg₂, hg⟩,
    fun ⟨g₁, hg₁, g₂, hg₂, hg⟩ ↦ ⟨(g₁, g₂), ⟨hg₁, hg₂⟩, hg⟩⟩

/-- Canonical group isomorphism `G₁ × G₂ ≃* tensorSubgroup G₁ G₂`. -/
noncomputable def tensorSubgroupMulEquiv (G₁ : Subgroup (GeneralAffineGroup r₁ F))
    (G₂ : Subgroup (GeneralAffineGroup r₂ F)) : (G₁ × G₂) ≃* tensorSubgroup G₁ G₂ :=
  (Subgroup.prodEquiv G₁ G₂).symm.trans
    ((G₁.prod G₂).equivMapOfInjective (tensorAffineHom F r₁ r₂) (tensorAffineHom_injective F r₁ r₂))

@[simp] theorem coe_tensorSubgroupMulEquiv_apply (G₁ : Subgroup (GeneralAffineGroup r₁ F))
    (G₂ : Subgroup (GeneralAffineGroup r₂ F)) (g₁ : G₁) (g₂ : G₂) :
    (tensorSubgroupMulEquiv G₁ G₂ (g₁, g₂) : GeneralAffineGroup (r₁ + r₂) F) =
      tensorAffineHom F r₁ r₂ (g₁.1, g₂.1) := by rfl

variable {G₁ : Subgroup (GeneralAffineGroup r₁ F)} {G₂ : Subgroup (GeneralAffineGroup r₂ F)}

/-- If `G₁ ≤ GeneralAffineGroup r₁ F` and `G₂ ≤ GeneralAffineGroup r₂ F` are regular subgroups,
then `tensorSubgroup G₁ G₂` is a regular subgroup of `GeneralAffineGroup (r₁ + r₂) F`. -/
theorem isRegularSubgroup_tensorSubgroup (hG₁ : IsRegularSubgroup G₁)
    (hG₂ : IsRegularSubgroup G₂) : IsRegularSubgroup (tensorSubgroup G₁ G₂) := by
  rw [isRegularSubgroup_iff_forall_existsUnique_transVec]; intro v
  obtain ⟨⟨a, b⟩, rfl⟩ := (vecSplitEquiv F r₁ r₂).symm.surjective v; rw [vecSplitEquiv_symm_apply]
  refine ⟨tensorSubgroupMulEquiv G₁ G₂ (hG₁.elemOfVec a, hG₂.elemOfVec b), by simp, fun g hg ↦ ?_⟩
  obtain ⟨⟨k₁, k₂⟩, rfl⟩ := (tensorSubgroupMulEquiv G₁ G₂).surjective g
  simp only [coe_tensorSubgroupMulEquiv_apply, tensorAffineHom_transVec] at hg
  have hab : (k₁.1.transVec, k₂.1.transVec) = (a, b) := by
    rw [← vecSplitEquiv_append F r₁ r₂ k₁.1.transVec k₂.1.transVec,
      ← vecSplitEquiv_append F r₁ r₂ a b, hg]
  rw [(hG₁.elemOfVec_eq_iff.mpr (congrArg Prod.fst hab)).symm,
    (hG₂.elemOfVec_eq_iff.mpr (congrArg Prod.snd hab)).symm]

@[simp, grind =] theorem elemOfVec_tensorSubgroup_append (hG₁ : IsRegularSubgroup G₁)
    (hG₂ : IsRegularSubgroup G₂) (a : Fin r₁ → F) (b : Fin r₂ → F) :
    (isRegularSubgroup_tensorSubgroup hG₁ hG₂).elemOfVec (Fin.append a b) =
      tensorSubgroupMulEquiv G₁ G₂ (hG₁.elemOfVec a, hG₂.elemOfVec b) :=
  (isRegularSubgroup_tensorSubgroup hG₁ hG₂).elemOfVec_eq_iff.mpr (by simp)

/-- Product automorphism $T_1 \otimes T_2$ of `tensorSubgroup G₁ G₂` sending
$g_1 \otimes g_2$ to $T_1(g_1) \otimes T_2(g_2)$. -/
noncomputable def tensorAut (T₁ : G₁ ≃* G₁) (T₂ : G₂ ≃* G₂) :
    tensorSubgroup G₁ G₂ ≃* tensorSubgroup G₁ G₂ :=
  (tensorSubgroupMulEquiv G₁ G₂).symm.trans
    ((MulEquiv.prodCongr T₁ T₂).trans (tensorSubgroupMulEquiv G₁ G₂))

theorem tensorAut_def (T₁ : G₁ ≃* G₁) (T₂ : G₂ ≃* G₂) :
    tensorAut T₁ T₂ = (tensorSubgroupMulEquiv G₁ G₂).symm.trans
      ((MulEquiv.prodCongr T₁ T₂).trans (tensorSubgroupMulEquiv G₁ G₂)) := by rfl
@[simp, grind =] theorem tensorAut_tensorSubgroupMulEquiv (T₁ : G₁ ≃* G₁) (T₂ : G₂ ≃* G₂)
    (g₁ : G₁) (g₂ : G₂) : tensorAut T₁ T₂ (tensorSubgroupMulEquiv G₁ G₂ (g₁, g₂)) =
      tensorSubgroupMulEquiv G₁ G₂ (T₁ g₁, T₂ g₂) := by
  rw [tensorAut_def, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply]; rfl

/-- The permutation of `Fin (r₁ + r₂) → F` induced by `tensorAut T₁ T₂` on
`tensorSubgroup G₁ G₂` equals `iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂)`. -/
theorem inducedPerm_tensorAut (hG₁ : IsRegularSubgroup G₁) (hG₂ : IsRegularSubgroup G₂)
    (T₁ : G₁ ≃* G₁) (T₂ : G₂ ≃* G₂) :
    (isRegularSubgroup_tensorSubgroup hG₁ hG₂).inducedPerm (tensorAut T₁ T₂) =
      iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂) := by
  refine Equiv.ext fun v ↦ ?_; obtain ⟨⟨a, b⟩, rfl⟩ := (vecSplitEquiv F r₁ r₂).symm.surjective v
  rw [vecSplitEquiv_symm_apply, IsRegularSubgroup.inducedPerm_apply,
    elemOfVec_tensorSubgroup_append, tensorAut_tensorSubgroupMulEquiv,
    coe_tensorSubgroupMulEquiv_apply, tensorAffineHom_transVec, iterPerm_append,
    IsRegularSubgroup.inducedPerm_apply, IsRegularSubgroup.inducedPerm_apply]

end TensorSubgroup

section TensorPropelinear

variable {F : Type*} [Field F] [Fintype F] {r₁ r₂ : ℕ}
  {G₁ : Subgroup (GeneralAffineGroup r₁ F)} {G₂ : Subgroup (GeneralAffineGroup r₂ F)}

/-- Over any finite field `F`, the Mollard code associated to the iteration
`iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂)` of two regular-subgroup-induced permutations
is propelinear. -/
theorem isPropelinear_mollardCode_iterPerm (hG₁ : IsRegularSubgroup G₁)
    (hG₂ : IsRegularSubgroup G₂) (T₁ : G₁ ≃* G₁) (T₂ : G₂ ≃* G₂) :
    IsPropelinear (mollardCode (iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂))) := by
  rw [← inducedPerm_tensorAut hG₁ hG₂ T₁ T₂]
  exact isPropelinear_mollardCode (isRegularSubgroup_tensorSubgroup hG₁ hG₂) (tensorAut T₁ T₂)

/-- `Fin`-indexed specialization of `isPropelinear_mollardCode_iterPerm`:
`mollardFinCode (iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂))` is propelinear. -/
theorem isPropelinear_mollardFinCode_iterPerm (hG₁ : IsRegularSubgroup G₁)
    (hG₂ : IsRegularSubgroup G₂) (T₁ : G₁ ≃* G₁) (T₂ : G₂ ≃* G₂) :
    IsPropelinear (mollardFinCode (iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂))) :=
  (isPropelinear_mollardFinCode_iff _).mpr (isPropelinear_mollardCode_iterPerm hG₁ hG₂ T₁ T₂)

/-- Combined statement for regular subgroup direct products over a finite field `F`:
`tensorAut T₁ T₂` on `tensorSubgroup G₁ G₂` induces
`iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂)`, and the resulting Mollard code is
propelinear. -/
theorem inducedPerm_tensorAut_and_isPropelinear (hG₁ : IsRegularSubgroup G₁)
    (hG₂ : IsRegularSubgroup G₂) (T₁ : G₁ ≃* G₁) (T₂ : G₂ ≃* G₂) :
    (isRegularSubgroup_tensorSubgroup hG₁ hG₂).inducedPerm (tensorAut T₁ T₂) =
        iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂) ∧
      IsPropelinear (mollardCode (iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂))) :=
  ⟨inducedPerm_tensorAut hG₁ hG₂ T₁ T₂, isPropelinear_mollardCode_iterPerm hG₁ hG₂ T₁ T₂⟩

/-- `Fin`-indexed counterpart of `inducedPerm_tensorAut_and_isPropelinear`. -/
theorem inducedPerm_tensorAut_and_isPropelinear_mollardFinCode (hG₁ : IsRegularSubgroup G₁)
    (hG₂ : IsRegularSubgroup G₂) (T₁ : G₁ ≃* G₁) (T₂ : G₂ ≃* G₂) :
    (isRegularSubgroup_tensorSubgroup hG₁ hG₂).inducedPerm (tensorAut T₁ T₂) =
        iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂) ∧
      IsPropelinear (mollardFinCode (iterPerm (hG₁.inducedPerm T₁) (hG₂.inducedPerm T₂))) :=
  ⟨inducedPerm_tensorAut hG₁ hG₂ T₁ T₂, isPropelinear_mollardFinCode_iterPerm hG₁ hG₂ T₁ T₂⟩

end TensorPropelinear

/-! ### 2. Coordinate-dimension congruence for `GeneralAffineGroup` -/

section CoordinateCongruence

private def reindexGL (F : Type*) [CommRing F] {r₁ r₂ : ℕ} (e : Fin r₁ ≃ Fin r₂) :
    Matrix.GeneralLinearGroup (Fin r₁) F ≃* Matrix.GeneralLinearGroup (Fin r₂) F where
  toFun M :=
    { val := M.1.submatrix e.symm e.symm, inv := M⁻¹.1.submatrix e.symm e.symm
      val_inv := by rw [Matrix.submatrix_mul_equiv]; simp [Matrix.submatrix_one_equiv]
      inv_val := by rw [Matrix.submatrix_mul_equiv]; simp [Matrix.submatrix_one_equiv] }
  invFun N :=
    { val := N.1.submatrix e e, inv := N⁻¹.1.submatrix e e
      val_inv := by rw [Matrix.submatrix_mul_equiv]; simp [Matrix.submatrix_one_equiv]
      inv_val := by rw [Matrix.submatrix_mul_equiv]; simp [Matrix.submatrix_one_equiv] }
  left_inv M := Units.ext (Matrix.ext fun i j ↦ by simp)
  right_inv N := Units.ext (Matrix.ext fun i j ↦ by simp)
  map_mul' M₁ M₂ := Units.ext (Matrix.submatrix_mul_equiv M₁.1 M₂.1 _ _ _).symm

private lemma mulVec_reindexGL {F : Type*} [CommRing F] {r₁ r₂ : ℕ} (e : Fin r₁ ≃ Fin r₂)
    (M : Matrix.GeneralLinearGroup (Fin r₁) F) (v : Fin r₁ → F) :
    (reindexGL F e M).1 *ᵥ Equiv.arrowCongr e (Equiv.refl F) v =
      Equiv.arrowCongr e (Equiv.refl F) (M.1 *ᵥ v) := by
  ext j; simp only [reindexGL, MulEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, Equiv.arrowCongr_apply]
  exact e.symm.sum_comp (fun i ↦ M.1 (e.symm j) i * v i)

/-- Group isomorphism `GeneralAffineGroup r₁ F ≃* GeneralAffineGroup r₂ F` induced by reindexing
coordinates along `e : Fin r₁ ≃ Fin r₂`. -/
def congrAffineEquiv (F : Type*) [CommRing F] {r₁ r₂ : ℕ} (e : Fin r₁ ≃ Fin r₂) :
    GeneralAffineGroup r₁ F ≃* GeneralAffineGroup r₂ F where
  toFun g := ⟨Equiv.arrowCongr e (Equiv.refl F) g.transVec, reindexGL F e g.linearMat⟩
  invFun h := ⟨Equiv.arrowCongr e.symm (Equiv.refl F) h.transVec, (reindexGL F e).symm h.linearMat⟩
  left_inv g := GeneralAffineGroup.ext (funext fun i ↦ by simp) ((reindexGL F e).left_inv _)
  right_inv h := GeneralAffineGroup.ext (funext fun j ↦ by simp) ((reindexGL F e).right_inv _)
  map_mul' g₁ g₂ := GeneralAffineGroup.ext
    (by rw [GeneralAffineGroup.mul_transVec, GeneralAffineGroup.mul_transVec, mulVec_reindexGL]
        ext j; simp)
    ((reindexGL F e).map_mul g₁.linearMat g₂.linearMat)

section CommRing

variable {F : Type*} [CommRing F] {r₁ r₂ : ℕ}

@[simp, grind =] theorem congrAffineEquiv_transVec (e : Fin r₁ ≃ Fin r₂)
    (g : GeneralAffineGroup r₁ F) :
    (congrAffineEquiv F e g).transVec = Equiv.arrowCongr e (Equiv.refl F) g.transVec := by rfl

/-- `congrAffineEquiv F e` is equivariant with respect to `Equiv.arrowCongr e (Equiv.refl F)`. -/
theorem congrAffineEquiv_smul (e : Fin r₁ ≃ Fin r₂) (g : GeneralAffineGroup r₁ F) (v : Fin r₁ → F) :
    congrAffineEquiv F e g • Equiv.arrowCongr e (Equiv.refl F) v =
      Equiv.arrowCongr e (Equiv.refl F) (g • v) := by
  change (congrAffineEquiv F e g).transVec + (reindexGL F e g.linearMat).1 *ᵥ _ = _
  rw [congrAffineEquiv_transVec, mulVec_reindexGL]; ext j; simp

/-- Transports a subgroup `G ≤ GeneralAffineGroup r₁ F` along `e : Fin r₁ ≃ Fin r₂`. -/
def congrSubgroup (e : Fin r₁ ≃ Fin r₂) (G : Subgroup (GeneralAffineGroup r₁ F)) :
    Subgroup (GeneralAffineGroup r₂ F) := G.map (congrAffineEquiv F e).toMonoidHom

/-- Transports regularity of `G ≤ GeneralAffineGroup r₁ F` along `e : Fin r₁ ≃ Fin r₂`. -/
theorem isRegularSubgroup_congrSubgroup (e : Fin r₁ ≃ Fin r₂)
    {G : Subgroup (GeneralAffineGroup r₁ F)} (hG : IsRegularSubgroup G) :
    IsRegularSubgroup (congrSubgroup e G) := by
  rw [isRegularSubgroup_def] at hG ⊢
  exact IsRegularAction.of_equiv ((congrAffineEquiv F e).subgroupMap G)
    (Equiv.arrowCongr e (Equiv.refl F)) (fun g v ↦ congrAffineEquiv_smul e g.1 v) hG

/-- Transports an automorphism `T : G ≃* G` to `congrSubgroup e G` along `e : Fin r₁ ≃ Fin r₂`. -/
def congrAut (e : Fin r₁ ≃ Fin r₂) {G : Subgroup (GeneralAffineGroup r₁ F)} (T : G ≃* G) :
    congrSubgroup e G ≃* congrSubgroup e G :=
  ((congrAffineEquiv F e).subgroupMap G).symm.trans (T.trans ((congrAffineEquiv F e).subgroupMap G))

/-- The permutation induced by `congrAut e T` equals the conjugation of `hG.inducedPerm T` by
`Equiv.arrowCongr e (Equiv.refl F)`. -/
theorem inducedPerm_congrAut (e : Fin r₁ ≃ Fin r₂) {G : Subgroup (GeneralAffineGroup r₁ F)}
    (hG : IsRegularSubgroup G) (T : G ≃* G) :
    (isRegularSubgroup_congrSubgroup e hG).inducedPerm (congrAut e T) =
      (Equiv.arrowCongr e (Equiv.refl F)).permCongr (hG.inducedPerm T) := by
  set eVec := Equiv.arrowCongr e (Equiv.refl F); set eSub := (congrAffineEquiv F e).subgroupMap G
  refine Equiv.ext fun w ↦ ?_; obtain ⟨a, rfl⟩ := eVec.surjective w
  have helem : (isRegularSubgroup_congrSubgroup e hG).elemOfVec (eVec a) = eSub (hG.elemOfVec a) :=
    (isRegularSubgroup_congrSubgroup e hG).elemOfVec_eq_iff.mpr (by simp [eSub, eVec])
  rw [IsRegularSubgroup.inducedPerm_apply, helem, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change (eSub (T (eSub.symm (eSub (hG.elemOfVec a))))).1.transVec = eVec (hG.inducedPerm T a)
  rw [MulEquiv.symm_apply_apply, IsRegularSubgroup.inducedPerm_apply]
  exact congrAffineEquiv_transVec e (T (hG.elemOfVec a)).1

end CommRing

/-- Transporting `(G, T)` along `e : Fin r₁ ≃ Fin r₂` preserves the distension of its induced
permutation. -/
@[simp] theorem distension_inducedPerm_congrAut {F : Type*} [Field F] [Fintype F] {r₁ r₂ : ℕ}
    (e : Fin r₁ ≃ Fin r₂) {G : Subgroup (GeneralAffineGroup r₁ F)}
    (hG : IsRegularSubgroup G) (T : G ≃* G) :
    distension ((isRegularSubgroup_congrSubgroup e hG).inducedPerm (congrAut e T)) =
      distension (hG.inducedPerm T) := by rw [inducedPerm_congrAut, distension_congr]

end CoordinateCongruence

/-! ### 3. Non-translation regular subgroup of `GA(2, ZMod q)` of distension `2` -/

section Vec2AndUpperShear

/-- Explicit `2`-component vector `(a, b)^T` on `Fin 2 → α`. -/
def vec2 {α : Type*} (a b : α) : Fin 2 → α := fun k ↦ if k = 0 then a else b
theorem vec2_def {α : Type*} (a b : α) : vec2 a b = fun k ↦ if k = 0 then a else b := by rfl
@[simp, grind =] theorem vec2_zero {α : Type*} (a b : α) : vec2 a b 0 = a := by rfl
@[simp, grind =] theorem vec2_one {α : Type*} (a b : α) : vec2 a b 1 = b := by rfl
@[simp] theorem vec2_zero_zero {R : Type*} [Zero R] : vec2 (0 : R) 0 = 0 := by
  ext k; fin_cases k <;> rfl

/-- Every vector `v : Fin 2 → α` equals `vec2 (v 0) (v 1)`. -/
theorem eq_vec2 {α : Type*} (v : Fin 2 → α) : v = vec2 (v 0) (v 1) := by ext k; fin_cases k <;> rfl

@[simp] theorem vec2_add {R : Type*} [Add R] (a₁ b₁ a₂ b₂ : R) :
    vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := by ext k; fin_cases k <;> rfl
@[simp] theorem vec2_sub {R : Type*} [Sub R] (a₁ b₁ a₂ b₂ : R) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := by ext k; fin_cases k <;> rfl
@[simp] theorem vec2_neg {R : Type*} [Neg R] (a b : R) : -vec2 a b = vec2 (-a) (-b) := by
  ext k; fin_cases k <;> rfl
@[simp] theorem vec2_smul {R M : Type*} [SMul R M] (c : R) (a b : M) :
    c • vec2 a b = vec2 (c • a) (c • b) := by ext k; fin_cases k <;> rfl
@[simp, grind =] theorem vec2_ext_iff {α : Type*} {a₁ b₁ a₂ b₂ : α} :
    vec2 a₁ b₁ = vec2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩

private def upperShearMat {R : Type*} [CommRing R] (c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then 1 else c) else (if j = 0 then 0 else 1)

private lemma upperShearMat_zero (R : Type*) [CommRing R] : upperShearMat (0 : R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma upperShearMat_mul {R : Type*} [CommRing R] (c₁ c₂ : R) :
    upperShearMat c₁ * upperShearMat c₂ = upperShearMat (c₁ + c₂) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [upperShearMat]; ring

/-- Invertible upper-triangular shear matrix $\binom{1\ c}{0\ 1} \in \mathrm{GL}(2, R)$. -/
def upperShearGL {R : Type*} [CommRing R] (c : R) : Matrix.GeneralLinearGroup (Fin 2) R where
  val := upperShearMat c
  inv := upperShearMat (-c)
  val_inv := by rw [upperShearMat_mul, add_neg_cancel, upperShearMat_zero]
  inv_val := by rw [upperShearMat_mul, neg_add_cancel, upperShearMat_zero]

@[simp] theorem upperShearGL_zero_zero {R : Type*} [CommRing R] (c : R) :
    (upperShearGL c : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by rfl
@[simp] theorem upperShearGL_zero_one {R : Type*} [CommRing R] (c : R) :
    (upperShearGL c : Matrix (Fin 2) (Fin 2) R) 0 1 = c := by rfl
@[simp] theorem upperShearGL_one_zero {R : Type*} [CommRing R] (c : R) :
    (upperShearGL c : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by rfl
@[simp] theorem upperShearGL_one_one {R : Type*} [CommRing R] (c : R) :
    (upperShearGL c : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by rfl
@[simp] theorem upperShearGL_zero {R : Type*} [CommRing R] : upperShearGL (0 : R) = 1 :=
  Units.ext (upperShearMat_zero R)
@[simp] theorem upperShearGL_inv {R : Type*} [CommRing R] (c : R) :
    (upperShearGL c)⁻¹ = upperShearGL (-c) := by exact Units.ext rfl

/-- Upper-triangular shear matrices add in their shear parameter:
`upperShearGL (c₁ + c₂) = upperShearGL c₁ * upperShearGL c₂`. -/
theorem upperShearGL_add {R : Type*} [CommRing R] (c₁ c₂ : R) :
    upperShearGL (c₁ + c₂) = upperShearGL c₁ * upperShearGL c₂ :=
  Units.ext (upperShearMat_mul c₁ c₂).symm

/-- Action $\binom{1\ c}{0\ 1}\binom{x}{y} = \binom{x + c y}{y}$ of `upperShearGL c` on
`vec2 x y`. -/
@[simp, grind =] theorem mulVec_upperShearGL_vec2 {R : Type*} [CommRing R] (c x y : R) :
    (upperShearGL c).1 *ᵥ vec2 x y = vec2 (x + c * y) y := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> simp

end Vec2AndUpperShear

section ExampleOne

private lemma two_ne_zero_zmod {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h2
  have hle : q ≤ 2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 q).mp h2); omega

/-- First generator $g = ((1, 0)^T, I_2) \in \mathrm{GA}(2, \mathbb{Z}_q)$. -/
def exampleG (q : ℕ) : GeneralAffineGroup 2 (ZMod q) := ⟨vec2 1 0, 1⟩
theorem exampleG_def (q : ℕ) : exampleG q = ⟨vec2 1 0, 1⟩ := by rfl

/-- Second generator $h = ((0, 1)^T, \binom{1\ 2}{0\ 1}) \in \mathrm{GA}(2, \mathbb{Z}_q)$. -/
def exampleH (q : ℕ) : GeneralAffineGroup 2 (ZMod q) := ⟨vec2 0 1, upperShearGL 2⟩
theorem exampleH_def (q : ℕ) : exampleH q = ⟨vec2 0 1, upperShearGL 2⟩ := by rfl

/-- Parametrized element $((x + y(y - 1), y)^T, \binom{1\ 2y}{0\ 1}) \in
\mathrm{GA}(2, \mathbb{Z}_q)$ representing $g^x h^y$. -/
def exampleElem (q : ℕ) (x y : ZMod q) : GeneralAffineGroup 2 (ZMod q) :=
  ⟨vec2 (x + y * (y - 1)) y, upperShearGL (2 * y)⟩

theorem exampleElem_def (q : ℕ) (x y : ZMod q) :
    exampleElem q x y = ⟨vec2 (x + y * (y - 1)) y, upperShearGL (2 * y)⟩ := by rfl
@[simp, grind =] theorem exampleElem_transVec (q : ℕ) (x y : ZMod q) :
    (exampleElem q x y).transVec = vec2 (x + y * (y - 1)) y := by rfl
@[simp, grind =] theorem exampleElem_linearMat (q : ℕ) (x y : ZMod q) :
    (exampleElem q x y).linearMat = upperShearGL (2 * y) := by rfl
@[simp] theorem exampleElem_zero_zero (q : ℕ) : exampleElem q 0 0 = 1 := by ext1 <;> simp
@[simp] theorem exampleElem_one_zero (q : ℕ) : exampleElem q 1 0 = exampleG q := by
  rw [exampleElem_def, exampleG_def]; ext1 <;> simp
@[simp] theorem exampleElem_zero_one (q : ℕ) : exampleElem q 0 1 = exampleH q := by
  rw [exampleElem_def, exampleH_def]; ext1 <;> simp

/-- Group law `exampleElem q (x₁ + x₂) (y₁ + y₂) = exampleElem q x₁ y₁ * exampleElem q x₂ y₂`. -/
theorem exampleElem_add (q : ℕ) (x₁ x₂ y₁ y₂ : ZMod q) :
    exampleElem q (x₁ + x₂) (y₁ + y₂) = exampleElem q x₁ y₁ * exampleElem q x₂ y₂ := by
  refine GeneralAffineGroup.ext ?_ ?_
  · simp only [GeneralAffineGroup.mul_transVec, exampleElem_transVec, exampleElem_linearMat,
      mulVec_upperShearGL_vec2, vec2_add, vec2_ext_iff, and_true]; ring
  · simp only [GeneralAffineGroup.mul_linearMat, exampleElem_linearMat, ← upperShearGL_add]
    congr 1; ring

/-- Distinct pairs `(x, y) : ZMod q × ZMod q` yield distinct translation vectors, hence
`exampleElem q` is injective. -/
theorem exampleElem_injective (q : ℕ) :
    Function.Injective (fun p : ZMod q × ZMod q ↦ exampleElem q p.1 p.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  obtain ⟨hx, rfl⟩ := vec2_ext_iff.mp (congrArg GeneralAffineGroup.transVec h)
  exact Prod.ext (add_right_cancel hx) rfl

/-- Injective group homomorphism `Multiplicative (ZMod q × ZMod q) →* GeneralAffineGroup 2 (ZMod q)`
sending `(x, y)` to `exampleElem q x y`. -/
def exampleElemHom (q : ℕ) :
    Multiplicative (ZMod q × ZMod q) →* GeneralAffineGroup 2 (ZMod q) where
  toFun p := exampleElem q (Multiplicative.toAdd p).1 (Multiplicative.toAdd p).2
  map_one' := exampleElem_zero_zero q
  map_mul' p₁ p₂ := exampleElem_add q (Multiplicative.toAdd p₁).1 (Multiplicative.toAdd p₂).1
    (Multiplicative.toAdd p₁).2 (Multiplicative.toAdd p₂).2

@[simp] theorem exampleElemHom_ofAdd (q : ℕ) (x y : ZMod q) :
    exampleElemHom q (Multiplicative.ofAdd (x, y)) = exampleElem q x y := by rfl

/-- The generators `exampleG q` and `exampleH q` commute in `GeneralAffineGroup 2 (ZMod q)`. -/
theorem commute_exampleG_exampleH (q : ℕ) : Commute (exampleG q) (exampleH q) := by
  change exampleG q * exampleH q = exampleH q * exampleG q
  rw [← exampleElem_one_zero, ← exampleElem_zero_one, ← exampleElem_add, ← exampleElem_add]; simp

/-- Natural-power formula $g^i = ((i, 0)^T, I_2)$ for `exampleG q`. -/
theorem exampleG_pow (q : ℕ) (i : ℕ) : exampleG q ^ i = exampleElem q i 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ih, ← exampleElem_one_zero, ← exampleElem_add]; push_cast; rw [add_zero]

/-- Natural-power formula $h^j = ((j(j - 1), j)^T, \binom{1\ 2j}{0\ 1})$ for `exampleH q`. -/
theorem exampleH_pow (q : ℕ) (j : ℕ) : exampleH q ^ j = exampleElem q 0 j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, ← exampleElem_zero_one, ← exampleElem_add]; push_cast; rw [add_zero]

/-- Closed power-product formula
$g^i h^j = ((i + j(j - 1), j)^T, \binom{1\ 2j}{0\ 1})$ in `GeneralAffineGroup 2 (ZMod q)`. -/
theorem exampleG_pow_mul_exampleH_pow (q : ℕ) (i j : ℕ) :
    exampleG q ^ i * exampleH q ^ j = exampleElem q i j := by
  rw [exampleG_pow, exampleH_pow, ← exampleElem_add, add_zero, zero_add]

/-- Commuted power-product formula
$h^i g^j = ((j + i(i - 1), i)^T, \binom{1\ 2i}{0\ 1})$ in `GeneralAffineGroup 2 (ZMod q)`. -/
theorem exampleH_pow_mul_exampleG_pow (q : ℕ) (i j : ℕ) :
    exampleH q ^ i * exampleG q ^ j = exampleElem q j i := by
  rw [((commute_exampleG_exampleH q).pow_pow j i).symm.eq, exampleG_pow_mul_exampleH_pow]

/-- Integer-power formula $g^i h^j = ((i + j(j - 1), j)^T, \binom{1\ 2j}{0\ 1})$ for all
`i j : ℤ`. -/
theorem exampleG_zpow_mul_exampleH_zpow (q : ℕ) (i j : ℤ) :
    exampleG q ^ i * exampleH q ^ j = exampleElem q i j := by
  have hg : exampleG q ^ i = exampleElem q i 0 := by
    rw [← exampleElem_one_zero, ← exampleElemHom_ofAdd, ← map_zpow, ← ofAdd_zsmul]
    simp [exampleElemHom_ofAdd]
  have hh : exampleH q ^ j = exampleElem q 0 j := by
    rw [← exampleElem_zero_one, ← exampleElemHom_ofAdd, ← map_zpow, ← ofAdd_zsmul]
    simp [exampleElemHom_ofAdd]
  rw [hg, hh, ← exampleElem_add, add_zero, zero_add]

/-- Counterexample refuting the misprinted upper-right entry $2i$ in the linear matrix of $g^i h^j$:
for every prime $q \ge 3$ and $(i, j) = (0, 1)$, entry $(0, 1)$ of $(g^0 h^1).\mathrm{linearMat}$
equals $2$, which is nonzero and therefore distinct from $2 \cdot 0$. -/
theorem exampleG_pow_mul_exampleH_pow_linearMat_ne_two_mul_i {q : ℕ} [Fact (Nat.Prime q)]
    (hq : 3 ≤ q) : ((exampleG q ^ (0 : ℕ) * exampleH q ^ (1 : ℕ)).linearMat :
      Matrix (Fin 2) (Fin 2) (ZMod q)) 0 1 ≠ 2 * ((0 : ℕ) : ZMod q) := by
  rw [exampleG_pow_mul_exampleH_pow]; simpa [exampleH_def] using two_ne_zero_zmod hq

/-- Subgroup $\langle g, h \rangle \le \mathrm{GA}(2, \mathbb{Z}_q)$ generated by `exampleG q` and
`exampleH q`. -/
def exampleSubgroup (q : ℕ) : Subgroup (GeneralAffineGroup 2 (ZMod q)) :=
  Subgroup.closure {exampleG q, exampleH q}
theorem exampleSubgroup_def (q : ℕ) :
    exampleSubgroup q = Subgroup.closure {exampleG q, exampleH q} := by rfl

/-- `exampleG q` belongs to `exampleSubgroup q`. -/
theorem exampleG_mem_exampleSubgroup (q : ℕ) : exampleG q ∈ exampleSubgroup q :=
  Subgroup.subset_closure (by simp)

/-- `exampleH q` belongs to `exampleSubgroup q`. -/
theorem exampleH_mem_exampleSubgroup (q : ℕ) : exampleH q ∈ exampleSubgroup q :=
  Subgroup.subset_closure (by simp)

/-- `exampleSubgroup q` coincides with the range of `exampleElemHom q`. -/
theorem exampleSubgroup_eq_range (q : ℕ) : exampleSubgroup q = (exampleElemHom q).range := by
  refine le_antisymm ?_ ?_
  · rw [exampleSubgroup_def, Subgroup.closure_le]; rintro γ (rfl | rfl)
    · exact ⟨Multiplicative.ofAdd (1, 0), exampleElem_one_zero q⟩
    · exact ⟨Multiplicative.ofAdd (0, 1), exampleElem_zero_one q⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨ix, hix⟩ := ZMod.intCast_surjective (Multiplicative.toAdd p).1
    obtain ⟨iy, hiy⟩ := ZMod.intCast_surjective (Multiplicative.toAdd p).2
    change exampleElem q (Multiplicative.toAdd p).1 (Multiplicative.toAdd p).2 ∈ exampleSubgroup q
    rw [← hix, ← hiy, ← exampleG_zpow_mul_exampleH_zpow]
    exact (exampleSubgroup q).mul_mem
      ((exampleSubgroup q).zpow_mem (exampleG_mem_exampleSubgroup q) ix)
      ((exampleSubgroup q).zpow_mem (exampleH_mem_exampleSubgroup q) iy)

@[simp, grind =] theorem mem_exampleSubgroup_iff {q : ℕ} {γ : GeneralAffineGroup 2 (ZMod q)} :
    γ ∈ exampleSubgroup q ↔ ∃ x y : ZMod q, exampleElem q x y = γ := by
  rw [exampleSubgroup_eq_range, MonoidHom.mem_range]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨(Multiplicative.toAdd p).1, (Multiplicative.toAdd p).2, hp⟩,
    fun ⟨x, y, hxy⟩ ↦ ⟨Multiplicative.ofAdd (x, y), hxy⟩⟩

/-- Group isomorphism `exampleSubgroup q ≃* Multiplicative (ZMod q × ZMod q)` identifying
$\langle g, h \rangle$ with $\mathbb{Z}_q^2$. -/
noncomputable def exampleSubgroupMulEquiv (q : ℕ) :
    exampleSubgroup q ≃* Multiplicative (ZMod q × ZMod q) :=
  (MulEquiv.subgroupCongr (exampleSubgroup_eq_range q)).trans
    (MonoidHom.ofInjective (f := exampleElemHom q)
      ((exampleElem_injective q).comp Multiplicative.toAdd.injective)).symm

@[simp] theorem coe_exampleSubgroupMulEquiv_symm_ofAdd (q : ℕ) (x y : ZMod q) :
    ((exampleSubgroupMulEquiv q).symm (Multiplicative.ofAdd (x, y)) :
      GeneralAffineGroup 2 (ZMod q)) = exampleElem q x y := by rfl

/-- `exampleSubgroup q` is a regular subgroup of `GeneralAffineGroup 2 (ZMod q)`. -/
theorem isRegularSubgroup_exampleSubgroup (q : ℕ) : IsRegularSubgroup (exampleSubgroup q) := by
  rw [isRegularSubgroup_iff_forall_existsUnique_transVec]; intro v
  let y := v 1; let x := v 0 - y * (y - 1)
  refine ⟨⟨exampleElem q x y, mem_exampleSubgroup_iff.mpr ⟨x, y, rfl⟩⟩,
    by rw [eq_vec2 v]; simp [x, y], ?_⟩
  rintro ⟨γ, hγ⟩ hvec; obtain ⟨x', y', rfl⟩ := mem_exampleSubgroup_iff.mp hγ
  rw [eq_vec2 v, exampleElem_transVec, vec2_ext_iff] at hvec; obtain ⟨hx', rfl⟩ := hvec
  have hxeq : x' = x := eq_sub_of_add_eq hx'; subst hxeq; rfl

/-- For every prime $q \ge 3$, `exampleSubgroup q` is not conjugate in
`GeneralAffineGroup 2 (ZMod q)` to `translationSubgroup 2 (ZMod q)`. -/
theorem not_isConj_exampleSubgroup_translationSubgroup {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q) :
    ¬ ∃ γ : GeneralAffineGroup 2 (ZMod q),
      (exampleSubgroup q).map (MulAut.conj γ).toMonoidHom = translationSubgroup 2 (ZMod q) := by
  rintro ⟨γ, hconj⟩
  have hmem : MulAut.conj γ (exampleH q) ∈ translationSubgroup 2 (ZMod q) := by
    rw [← hconj, Subgroup.mem_map]; exact ⟨exampleH q, exampleH_mem_exampleSubgroup q, rfl⟩
  rw [mem_translationSubgroup_iff, MulAut.conj_apply, GeneralAffineGroup.mul_linearMat,
    GeneralAffineGroup.mul_linearMat, GeneralAffineGroup.inv_linearMat,
    mul_inv_eq_iff_eq_mul, one_mul] at hmem
  have hlin : (exampleH q).linearMat = 1 := mul_left_cancel (hmem.trans (mul_one γ.linearMat).symm)
  have h01 : (exampleH q).linearMat.1 0 1 =
      (1 : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)).1 0 1 := by rw [hlin]
  rw [exampleH_def] at h01; exact two_ne_zero_zmod hq h01

/-- Generator-swapping involution $T(g^i h^j) = g^j h^i$ on `exampleSubgroup q`. -/
noncomputable def exampleAut (q : ℕ) : exampleSubgroup q ≃* exampleSubgroup q :=
  (exampleSubgroupMulEquiv q).trans
    (AddEquiv.prodComm.toMultiplicative.trans (exampleSubgroupMulEquiv q).symm)

@[simp] theorem exampleAut_symm (q : ℕ) : (exampleAut q).symm = exampleAut q := by
  refine MulEquiv.ext fun x ↦ (exampleSubgroupMulEquiv q).injective ?_
  obtain ⟨p, rfl⟩ := (exampleSubgroupMulEquiv q).symm.surjective x
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective p; simp [exampleAut]
@[simp] theorem exampleAut_apply_apply (q : ℕ) (x : exampleSubgroup q) :
    exampleAut q (exampleAut q x) = x := by simp [exampleAut]
@[simp] theorem coe_exampleAut_ofAdd (q : ℕ) (x y : ZMod q) :
    (exampleAut q ((exampleSubgroupMulEquiv q).symm (Multiplicative.ofAdd (x, y))) :
      GeneralAffineGroup 2 (ZMod q)) = exampleElem q y x := by simp [exampleAut]

/-- Explicit action $T(g^i h^j) = g^j h^i$ of `exampleAut q` on generator products. -/
theorem exampleAut_pow (q : ℕ) (i j : ℕ) :
    (exampleAut q ⟨exampleG q ^ i * exampleH q ^ j,
      (exampleSubgroup q).mul_mem ((exampleSubgroup q).pow_mem (exampleG_mem_exampleSubgroup q) i)
        ((exampleSubgroup q).pow_mem (exampleH_mem_exampleSubgroup q) j)⟩ :
      GeneralAffineGroup 2 (ZMod q)) = exampleG q ^ j * exampleH q ^ i := by
  have heq : (⟨exampleG q ^ i * exampleH q ^ j,
      (exampleSubgroup q).mul_mem ((exampleSubgroup q).pow_mem (exampleG_mem_exampleSubgroup q) i)
        ((exampleSubgroup q).pow_mem (exampleH_mem_exampleSubgroup q) j)⟩ : exampleSubgroup q) =
      (exampleSubgroupMulEquiv q).symm (Multiplicative.ofAdd ((i : ZMod q), (j : ZMod q))) :=
    Subtype.ext ((exampleG_pow_mul_exampleH_pow q i j).trans
      (coe_exampleSubgroupMulEquiv_symm_ofAdd q i j).symm)
  rw [heq, coe_exampleAut_ofAdd, exampleG_pow_mul_exampleH_pow]

/-- Permutation $\tau \in \mathrm{Sym}(\mathbb{Z}_q^2)$ induced by `exampleAut q` on
`exampleSubgroup q`. -/
noncomputable def examplePerm (q : ℕ) : Equiv.Perm (Fin 2 → ZMod q) :=
  (isRegularSubgroup_exampleSubgroup q).inducedPerm (exampleAut q)
theorem examplePerm_def (q : ℕ) :
    examplePerm q = (isRegularSubgroup_exampleSubgroup q).inducedPerm (exampleAut q) := by rfl
@[simp] theorem examplePerm_zero (q : ℕ) : examplePerm q 0 = 0 :=
  (isRegularSubgroup_exampleSubgroup q).inducedPerm_zero (exampleAut q)

/-- Parametric formula $\tau\binom{i + j(j - 1)}{j} = \binom{j + i(i - 1)}{i}$ for
`examplePerm q`. -/
@[simp, grind =] theorem examplePerm_vec2_param (q : ℕ) (i j : ZMod q) :
    examplePerm q (vec2 (i + j * (j - 1)) j) = vec2 (j + i * (i - 1)) i := by
  rw [examplePerm_def, IsRegularSubgroup.inducedPerm_apply]
  have helem : (isRegularSubgroup_exampleSubgroup q).elemOfVec (vec2 (i + j * (j - 1)) j) =
      (exampleSubgroupMulEquiv q).symm (Multiplicative.ofAdd (i, j)) := by
    refine (isRegularSubgroup_exampleSubgroup q).elemOfVec_eq_iff.mpr ?_
    rw [coe_exampleSubgroupMulEquiv_symm_ofAdd, exampleElem_transVec]
  rw [helem, coe_exampleAut_ofAdd, exampleElem_transVec]

/-- Explicit coordinate formula for `examplePerm q` on arbitrary `vec2 x y`. -/
theorem examplePerm_vec2 (q : ℕ) (x y : ZMod q) :
    examplePerm q (vec2 x y) =
      vec2 (y + (x - y * (y - 1)) * (x - y * (y - 1) - 1)) (x - y * (y - 1)) := by
  have hx : vec2 x y = vec2 ((x - y * (y - 1)) + y * (y - 1)) y := by simp
  conv_lhs => rw [hx]; exact examplePerm_vec2_param q (x - y * (y - 1)) y

/-- Evaluation $\tau\binom{1}{0} = \binom{0}{1}$ for `examplePerm q`. -/
@[simp] theorem examplePerm_one_zero (q : ℕ) : examplePerm q (vec2 1 0) = vec2 0 1 := by
  rw [examplePerm_vec2]; simp

/-- Evaluation $\tau\binom{0}{1} = \binom{1}{0}$ for `examplePerm q`. -/
@[simp] theorem examplePerm_zero_one (q : ℕ) : examplePerm q (vec2 0 1) = vec2 1 0 := by
  rw [examplePerm_vec2]; simp

/-- Evaluation $\tau\binom{5}{-2} = \binom{0}{-1}$ for `examplePerm q` (`(i, j) = (-1, -2)`). -/
@[simp] theorem examplePerm_five_neg_two (q : ℕ) : examplePerm q (vec2 5 (-2)) = vec2 0 (-1) := by
  rw [examplePerm_vec2, vec2_ext_iff]; exact ⟨by ring, by ring⟩

/-- Evaluation $\tau\binom{2}{2} = \binom{2}{0}$ for `examplePerm q` (`(i, j) = (0, 2)`). -/
@[simp] theorem examplePerm_two_two (q : ℕ) : examplePerm q (vec2 2 2) = vec2 2 0 := by
  rw [examplePerm_vec2, vec2_ext_iff]; exact ⟨by ring, by ring⟩

/-- For every prime $q \ge 3$, `examplePerm q` has distension `2`. -/
theorem distension_examplePerm {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q) :
    distension (examplePerm q) = 2 := by
  set L := linearEvalSubmodule (ZMod q) 2 ⊔ (linearEvalSubmodule (ZMod q) 2).map
    (LinearEquiv.funCongrLeft (ZMod q) (ZMod q) (examplePerm q)).toLinearMap
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq
  let f : Fin 4 → ((Fin 2 → ZMod q) → ZMod q) :=
    ![fun v ↦ v 0, fun v ↦ v 1, fun v ↦ examplePerm q v 0, fun v ↦ examplePerm q v 1]
  have hf_mem : ∀ k : Fin 4, f k ∈ L := fun k ↦ by
    fin_cases k
    · exact Submodule.mem_sup_left (proj_mem_linearEvalSubmodule (ZMod q) 0)
    · exact Submodule.mem_sup_left (proj_mem_linearEvalSubmodule (ZMod q) 1)
    · exact Submodule.mem_sup_right ⟨fun v ↦ v 0, proj_mem_linearEvalSubmodule (ZMod q) 0, rfl⟩
    · exact Submodule.mem_sup_right ⟨fun v ↦ v 1, proj_mem_linearEvalSubmodule (ZMod q) 1, rfl⟩
  have hf_li : LinearIndependent (ZMod q) f := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have heval : ∀ v : Fin 2 → ZMod q,
        c 0 * v 0 + c 1 * v 1 + c 2 * examplePerm q v 0 + c 3 * examplePerm q v 1 = 0 := fun v ↦ by
      have hv := congrFun hc v; rw [Fin.sum_univ_four] at hv; simpa [f, add_assoc] using hv
    have hb0 := heval (vec2 1 0); rw [examplePerm_one_zero] at hb0
    simp only [vec2_zero, vec2_one, mul_one, mul_zero, add_zero] at hb0
    have hb1 := heval (vec2 0 1); rw [examplePerm_zero_one] at hb1
    simp only [vec2_zero, vec2_one, mul_one, mul_zero, add_zero, zero_add] at hb1
    have hb3 := heval (vec2 2 2); rw [examplePerm_two_two] at hb3
    simp only [vec2_zero, vec2_one, mul_zero, add_zero] at hb3
    have hc0_two : 2 * c 0 = 0 := by
      calc 2 * c 0 = (c 0 * 2 + c 1 * 2 + c 2 * 2) - 2 * (c 1 + c 2) := by ring
        _ = 0 := by rw [hb3, hb1, mul_zero, sub_self]
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0_two).resolve_left h2ne
    have hc3 : c 3 = 0 := by rwa [hc0, zero_add] at hb0
    have hb2 := heval (vec2 5 (-2)); rw [examplePerm_five_neg_two] at hb2
    simp only [vec2_zero, vec2_one, hc0, hc3, zero_mul, mul_zero, add_zero, zero_add] at hb2
    have hc1_two : 2 * c 1 = 0 := by
      calc 2 * c 1 = -(c 1 * (-2)) := by ring
        _ = 0 := by rw [hb2, neg_zero]
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hc1_two).resolve_left h2ne
    have hc2 : c 2 = 0 := by rwa [hc1, zero_add] at hb1
    intro k; fin_cases k <;> assumption
  have hge : 4 ≤ Module.finrank (ZMod q) ↥L := by
    simpa using (LinearIndependent.of_comp L.subtype
      (v := fun k ↦ (⟨f k, hf_mem k⟩ : ↥L)) hf_li).fintype_card_le_finrank
  have hle : distension (examplePerm q) ≤ 2 := distension_le (examplePerm_zero q)
  rw [distension_eq_finrank_linearEval_sup_sub (examplePerm_zero q)] at hle ⊢
  change Module.finrank (ZMod q) ↥L - 2 ≤ 2 at hle
  change Module.finrank (ZMod q) ↥L - 2 = 2; omega

/-- For every prime $q \ge 3$, the stacked parity-check matrix
$\binom{H_D}{H_D \circ \tau}$ for `examplePerm q` has rank `5`. -/
theorem rank_fromRows_affineParityCheck_examplePerm {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q) :
    (Matrix.fromRows (affineParityCheck (ZMod q) 2)
      ((affineParityCheck (ZMod q) 2).submatrix id (examplePerm q))).rank = 5 := by
  have hdist := distension_eq_rank_fromRows_sub' (examplePerm q)
  rw [distension_examplePerm hq, finrank_euclideanDual_affineComp] at hdist; omega

end ExampleOne

/-! ### 4. Infinite series of `q`-ary propelinear `1`-perfect codes with prescribed ranks -/

section InfiniteSeries

/-- Iterated direct product of `i` copies of `exampleSubgroup q` inside
`GeneralAffineGroup (2 * i) (ZMod q)`. -/
def iterExampleSubgroup (q : ℕ) : (i : ℕ) → Subgroup (GeneralAffineGroup (2 * i) (ZMod q))
  | 0 => translationSubgroup 0 (ZMod q)
  | i + 1 => tensorSubgroup (iterExampleSubgroup q i) (exampleSubgroup q)

/-- Every `iterExampleSubgroup q i` is a regular subgroup of
`GeneralAffineGroup (2 * i) (ZMod q)`. -/
theorem isRegularSubgroup_iterExampleSubgroup (q : ℕ) :
    (i : ℕ) → IsRegularSubgroup (iterExampleSubgroup q i)
  | 0 => isRegularSubgroup_translationSubgroup 0 (ZMod q)
  | i + 1 => isRegularSubgroup_tensorSubgroup (isRegularSubgroup_iterExampleSubgroup q i)
      (isRegularSubgroup_exampleSubgroup q)

/-- Iterated product automorphism $T^{\otimes i}$ on `iterExampleSubgroup q i`. -/
noncomputable def iterExampleAut (q : ℕ) :
    (i : ℕ) → iterExampleSubgroup q i ≃* iterExampleSubgroup q i
  | 0 => MulEquiv.refl (translationSubgroup 0 (ZMod q))
  | i + 1 => tensorAut (iterExampleAut q i) (exampleAut q)

/-- Induced permutation $\tau \mid \dots \mid \tau$ on `Fin (2 * i) → ZMod q` arising from
`iterExampleAut q i`. -/
noncomputable def iterExamplePerm (q i : ℕ) : Equiv.Perm (Fin (2 * i) → ZMod q) :=
  (isRegularSubgroup_iterExampleSubgroup q i).inducedPerm (iterExampleAut q i)
theorem iterExamplePerm_def (q i : ℕ) : iterExamplePerm q i =
    (isRegularSubgroup_iterExampleSubgroup q i).inducedPerm (iterExampleAut q i) := by rfl
@[simp] theorem iterExamplePerm_zero_vec (q i : ℕ) : iterExamplePerm q i 0 = 0 :=
  (isRegularSubgroup_iterExampleSubgroup q i).inducedPerm_zero (iterExampleAut q i)

/-- For every prime $q \ge 3$ and `i : ℕ`, `iterExamplePerm q i` has distension `2 * i`. -/
theorem distension_iterExamplePerm {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q) (i : ℕ) :
    distension (iterExamplePerm q i) = 2 * i := by
  induction i with
  | zero =>
    rw [iterExamplePerm_def]
    change distension ((isRegularSubgroup_translationSubgroup 0 (ZMod q)).inducedPerm
      (MulEquiv.refl _)) = 0
    rw [IsRegularSubgroup.inducedPerm_refl, distension_refl]
  | succ i ih =>
    have hstep : iterExamplePerm q (i + 1) = iterPerm (iterExamplePerm q i) (examplePerm q) := by
      rw [iterExamplePerm_def, iterExamplePerm_def, examplePerm_def]
      exact inducedPerm_tensorAut (isRegularSubgroup_iterExampleSubgroup q i)
        (isRegularSubgroup_exampleSubgroup q) (iterExampleAut q i) (exampleAut q)
    rw [hstep, distension_iterPerm (iterExamplePerm_zero_vec q i) (examplePerm_zero q),
      ih, distension_examplePerm hq]; omega

/-- Regular subgroup of `GeneralAffineGroup r (ZMod q)` obtained by tensoring `i` copies of
`exampleSubgroup q` with `translationSubgroup (r - 2 * i) (ZMod q)` when `i ≤ r / 2`. -/
def seriesSubgroup (q r i : ℕ) (hi : i ≤ r / 2) : Subgroup (GeneralAffineGroup r (ZMod q)) :=
  congrSubgroup (finCongr (by omega : 2 * i + (r - 2 * i) = r))
    (tensorSubgroup (iterExampleSubgroup q i) (translationSubgroup (r - 2 * i) (ZMod q)))

/-- `seriesSubgroup q r i hi` is a regular subgroup of `GeneralAffineGroup r (ZMod q)`. -/
theorem isRegularSubgroup_seriesSubgroup (q r i : ℕ) (hi : i ≤ r / 2) :
    IsRegularSubgroup (seriesSubgroup q r i hi) :=
  isRegularSubgroup_congrSubgroup _
    (isRegularSubgroup_tensorSubgroup (isRegularSubgroup_iterExampleSubgroup q i)
      (isRegularSubgroup_translationSubgroup (r - 2 * i) (ZMod q)))

/-- Automorphism of `seriesSubgroup q r i hi` acting as `iterExampleAut q i` on the first `2 * i`
coordinates and the identity on the remaining `r - 2 * i` coordinates. -/
noncomputable def seriesAut (q r i : ℕ) (hi : i ≤ r / 2) :
    seriesSubgroup q r i hi ≃* seriesSubgroup q r i hi :=
  congrAut (finCongr (by omega : 2 * i + (r - 2 * i) = r))
    (tensorAut (iterExampleAut q i) (MulEquiv.refl (translationSubgroup (r - 2 * i) (ZMod q))))

/-- Permutation $\tau \mid \dots \mid \tau \mid \mathrm{id} \mid \dots \mid \mathrm{id}$ of
`Fin r → ZMod q` induced by `seriesAut q r i hi`. -/
noncomputable def seriesPerm (q r i : ℕ) (hi : i ≤ r / 2) : Equiv.Perm (Fin r → ZMod q) :=
  (isRegularSubgroup_seriesSubgroup q r i hi).inducedPerm (seriesAut q r i hi)
@[simp] theorem seriesPerm_zero_vec (q r i : ℕ) (hi : i ≤ r / 2) : seriesPerm q r i hi 0 = 0 :=
  (isRegularSubgroup_seriesSubgroup q r i hi).inducedPerm_zero (seriesAut q r i hi)

/-- For every prime $q \ge 3$ and `i ≤ r / 2`, `seriesPerm q r i hi` has distension `2 * i`. -/
theorem distension_seriesPerm {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q) (r i : ℕ)
    (hi : i ≤ r / 2) : distension (seriesPerm q r i hi) = 2 * i := by
  let e : Fin (2 * i + (r - 2 * i)) ≃ Fin r := finCongr (by omega)
  let hReg := isRegularSubgroup_tensorSubgroup (isRegularSubgroup_iterExampleSubgroup q i)
    (isRegularSubgroup_translationSubgroup (r - 2 * i) (ZMod q))
  let T := tensorAut (iterExampleAut q i)
    (MulEquiv.refl (translationSubgroup (r - 2 * i) (ZMod q)))
  have hperm : seriesPerm q r i hi = (isRegularSubgroup_congrSubgroup e hReg).inducedPerm
      (congrAut e T) := rfl
  rw [hperm, distension_inducedPerm_congrAut e hReg T,
    inducedPerm_tensorAut (isRegularSubgroup_iterExampleSubgroup q i)
      (isRegularSubgroup_translationSubgroup (r - 2 * i) (ZMod q)),
    ← iterExamplePerm_def, IsRegularSubgroup.inducedPerm_refl,
    distension_iterPerm (iterExamplePerm_zero_vec q i) rfl,
    distension_iterExamplePerm hq i, distension_refl, add_zero]

/-- For every prime $q \ge 3$ and `i ≤ r / 2`, `mollardCode (seriesPerm q r i hi)` has rank
`(q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 * i`. -/
theorem codeRank_mollardCode_seriesPerm {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q) (r i : ℕ)
    (hi : i ≤ r / 2) : codeRank (ZMod q) (mollardCode (seriesPerm q r i hi)) =
      (q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 * i := by
  rw [codeRank_mollardCode (seriesPerm_zero_vec q r i hi), ZMod.card q,
    distension_seriesPerm hq r i hi]

/-- For every prime $q \ge 3$ and `i ≤ r / 2`, `mollardFinCode (seriesPerm q r i hi)` has rank
`(q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 * i`. -/
theorem codeRank_mollardFinCode_seriesPerm {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q) (r i : ℕ)
    (hi : i ≤ r / 2) : codeRank (ZMod q) (mollardFinCode (seriesPerm q r i hi)) =
      (q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 * i := by
  rw [codeRank_mollardFinCode_eq, codeRank_mollardCode_seriesPerm hq r i hi]

private lemma isPerfectCode_coordEquiv_fin {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq α] (e : ι ≃ κ) {C : Set (ι → α)} {t : ℕ} (hC : TauCeti.IsPerfectCode C t) :
    TauCeti.IsPerfectCode ((fun w k ↦ w (e.symm k)) '' C) t := by
  rw [TauCeti.isPerfectCode_iff_existsUnique] at hC ⊢; intro y
  obtain ⟨c, ⟨hc, hyc⟩, huniq⟩ := hC (y ∘ e)
  refine ⟨c ∘ e.symm, ⟨⟨c, hc, rfl⟩, ?_⟩, ?_⟩
  · rw [TauCeti.mem_hammingBall] at hyc ⊢
    have hy_eq : y = (y ∘ e) ∘ e.symm := funext fun k ↦ by simp
    rwa [hy_eq, Equiv.hammingDist_comp]
  · rintro c' ⟨⟨w, hw, rfl⟩, hy'⟩
    have hw_eq : w = c := huniq w ⟨hw, by
      rw [TauCeti.mem_hammingBall] at hy' ⊢
      change hammingDist (w ∘ e.symm) y ≤ t at hy'
      have hy_eq : y = (y ∘ e) ∘ e.symm := funext fun k ↦ by simp
      rwa [hy_eq, Equiv.hammingDist_comp] at hy'⟩
    subst hw_eq; rfl

/-- Whenever `τ 0 = 0` and `0 < distension τ`, `mollardCode τ` is strictly smaller than its linear
span `codeSpan F (mollardCode τ)` (hence genuinely nonlinear). -/
theorem codeSpan_mollardCode_ne_of_pos_distension {F : Type*} [Field F] [Fintype F] {r : ℕ}
    {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0) (hd : 0 < distension τ) :
    (codeSpan F (mollardCode τ) :
      Set (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F)) ≠ mollardCode τ := by
  intro hlin
  have hcard_span : Nat.card (codeSpan F (mollardCode τ)) =
      Fintype.card F ^
        ((Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1) - r - 1 + distension τ) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, codeSpan_def,
      ← codeRank_def, codeRank_mollardCode hτ]
  have hcard_eq : Nat.card (codeSpan F (mollardCode τ)) = Nat.card (mollardCode τ) :=
    congrArg (fun S : Set _ ↦ Nat.card S) hlin
  rw [hcard_span, natCard_mollardCode τ] at hcard_eq
  have hexp := Nat.pow_right_injective Fintype.one_lt_card hcard_eq
  omega

/-- For every prime $q \ge 3$, $r \in \mathbb{N}$, and $0 \le i \le \lfloor r / 2 \rfloor$, there
exists a regular subgroup $G \le \mathrm{GA}(r, \mathbb{Z}_q)$ and an automorphism
$T \in \mathrm{Aut}(G)$ such that `mollardCode (hG.inducedPerm T)` is propelinear, `1`-perfect, of
coordinate length `(q ^ (r + 1) - 1) / (q - 1)`, and of rank
`(q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 * i` (generalizing $r \ge 2$ to all $r \in \mathbb{N}$). -/
theorem exists_mollardCode_propelinear_perfect_of_rank {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q)
    {r i : ℕ} (hi : i ≤ r / 2) :
    ∃ (G : Subgroup (GeneralAffineGroup r (ZMod q))) (hG : IsRegularSubgroup G) (T : G ≃* G),
      IsPropelinear (mollardCode (hG.inducedPerm T)) ∧
        TauCeti.IsPerfectCode (mollardCode (hG.inducedPerm T)) 1 ∧
        Fintype.card (Projectivization (ZMod q) (Fin r → ZMod q) ⊕ (Fin r → ZMod q)) =
          (q ^ (r + 1) - 1) / (q - 1) ∧
        codeRank (ZMod q) (mollardCode (hG.inducedPerm T)) =
          (q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 * i :=
  ⟨seriesSubgroup q r i hi, isRegularSubgroup_seriesSubgroup q r i hi, seriesAut q r i hi,
    isPropelinear_mollardCode (isRegularSubgroup_seriesSubgroup q r i hi) (seriesAut q r i hi),
    isPerfectCode_mollardCode (seriesPerm q r i hi), by rw [card_mollardCoord, ZMod.card q],
    codeRank_mollardCode_seriesPerm hq r i hi⟩

/-- `Fin`-indexed Mollard-code formulation of the infinite series: for every prime $q \ge 3$,
$r \in \mathbb{N}$, and $i \le r / 2$, there exists `τ : Equiv.Perm (Fin r → ZMod q)` such that
`mollardFinCode τ` is propelinear, `1`-perfect, and has rank
`(q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 * i`. -/
theorem exists_mollardFinCode_propelinear_perfect_of_rank {q : ℕ} [Fact (Nat.Prime q)]
    (hq : 3 ≤ q) {r i : ℕ} (hi : i ≤ r / 2) :
    ∃ τ : Equiv.Perm (Fin r → ZMod q),
      IsPropelinear (mollardFinCode τ) ∧ TauCeti.IsPerfectCode (mollardFinCode τ) 1 ∧
        codeRank (ZMod q) (mollardFinCode τ) = (q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 * i := by
  obtain ⟨G, hG, T, hprop, -, -, hrk⟩ := exists_mollardCode_propelinear_perfect_of_rank hq hi
  exact ⟨hG.inducedPerm T, (isPropelinear_mollardFinCode_iff _).mpr hprop,
    isPerfectCode_mollardFinCode (hG.inducedPerm T),
    (codeRank_mollardFinCode_eq (hG.inducedPerm T)).trans hrk⟩

/-- Standard `Fin ((q ^ (r + 1) - 1) / (q - 1)) → ZMod q` formulation of the infinite series: for
every prime $q \ge 3$, $r \in \mathbb{N}$, and $i \le r / 2$, there exists a propelinear
`1`-perfect code `S` of length `(q ^ (r + 1) - 1) / (q - 1)` over `ZMod q` with rank
`(q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 * i`. -/
theorem exists_propelinear_perfect_code_of_rank {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q)
    {r i : ℕ} (hi : i ≤ r / 2) :
    ∃ S : Set (Fin ((q ^ (r + 1) - 1) / (q - 1)) → ZMod q),
      IsPropelinear S ∧ TauCeti.IsPerfectCode S 1 ∧
        codeRank (ZMod q) S = (q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 * i := by
  obtain ⟨τ, hprop, hperf, hrk⟩ := exists_mollardFinCode_propelinear_perfect_of_rank hq hi
  let e : Fin ((Fintype.card (ZMod q) ^ (r + 1) - 1) / (Fintype.card (ZMod q) - 1)) ≃
      Fin ((q ^ (r + 1) - 1) / (q - 1)) := finCongr (by rw [ZMod.card q])
  refine ⟨(fun w k ↦ w (e.symm k)) '' mollardFinCode τ, hprop.of_coordEquiv e,
    isPerfectCode_coordEquiv_fin e hperf, ?_⟩
  rw [codeRank_coordEquiv (ZMod q) e, hrk]

/-- Whenever $q \ge 3$ is prime and $r \ge 2$ (so $1 \le \lfloor r / 2 \rfloor$), there exist at
least two propelinear `1`-perfect codes `S₀, S₁` over `ZMod q` of length
`(q ^ (r + 1) - 1) / (q - 1)` with distinct ranks, where `S₁` has rank
`(q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2` and is genuinely nonlinear. -/
theorem exists_nonlinear_propelinear_perfect_code {q : ℕ} [Fact (Nat.Prime q)] (hq : 3 ≤ q)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ S₀ S₁ : Set (Fin ((q ^ (r + 1) - 1) / (q - 1)) → ZMod q),
      IsPropelinear S₀ ∧ TauCeti.IsPerfectCode S₀ 1 ∧
        codeRank (ZMod q) S₀ = (q ^ (r + 1) - 1) / (q - 1) - r - 1 ∧
      IsPropelinear S₁ ∧ TauCeti.IsPerfectCode S₁ 1 ∧
        codeRank (ZMod q) S₁ = (q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 ∧
      S₀ ≠ S₁ ∧
        (codeSpan (ZMod q) S₁ : Set (Fin ((q ^ (r + 1) - 1) / (q - 1)) → ZMod q)) ≠ S₁ := by
  have hi0 : 0 ≤ r / 2 := Nat.zero_le _
  have hi1 : 1 ≤ r / 2 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
  obtain ⟨S₀, hp₀, hperf₀, hrk₀⟩ := exists_propelinear_perfect_code_of_rank hq hi0
  let τ₁ := seriesPerm q r 1 hi1
  let e : Fin ((Fintype.card (ZMod q) ^ (r + 1) - 1) / (Fintype.card (ZMod q) - 1)) ≃
      Fin ((q ^ (r + 1) - 1) / (q - 1)) := finCongr (by rw [ZMod.card q])
  let eFull : (Projectivization (ZMod q) (Fin r → ZMod q) ⊕ (Fin r → ZMod q)) ≃
      Fin ((q ^ (r + 1) - 1) / (q - 1)) := (mollardCoordEquiv (ZMod q) r).trans e
  let S₁ : Set (Fin ((q ^ (r + 1) - 1) / (q - 1)) → ZMod q) :=
    (fun w k ↦ w (e.symm k)) '' mollardFinCode τ₁
  have hp₁ : IsPropelinear S₁ :=
    ((isPropelinear_mollardFinCode_iff τ₁).mpr
      (isPropelinear_mollardCode (isRegularSubgroup_seriesSubgroup q r 1 hi1)
        (seriesAut q r 1 hi1))).of_coordEquiv e
  have hperf₁ : TauCeti.IsPerfectCode S₁ 1 :=
    isPerfectCode_coordEquiv_fin e (isPerfectCode_mollardFinCode τ₁)
  have hrk₁ : codeRank (ZMod q) S₁ = (q ^ (r + 1) - 1) / (q - 1) - r - 1 + 2 := by
    simpa [S₁, τ₁] using (codeRank_coordEquiv (ZMod q) e (mollardFinCode τ₁)).trans
      (codeRank_mollardFinCode_seriesPerm hq r 1 hi1)
  have hrk₀' : codeRank (ZMod q) S₀ = (q ^ (r + 1) - 1) / (q - 1) - r - 1 := by simpa using hrk₀
  have hne : S₀ ≠ S₁ := fun h ↦ by have := h ▸ hrk₀'; omega
  have hS₁_eq : S₁ = (fun w k ↦ w (eFull.symm k)) '' mollardCode τ₁ := by
    ext u; simp only [S₁, mollardFinCode_def, Set.mem_image, eFull, Equiv.symm_trans_apply]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have hnonlin : (codeSpan (ZMod q) S₁ : Set _) ≠ S₁ := by
    intro hlin
    apply codeSpan_mollardCode_ne_of_pos_distension (seriesPerm_zero_vec q r 1 hi1)
      (by rw [distension_seriesPerm hq r 1 hi1]; omega)
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (by rw [codeSpan_def]; exact Submodule.subset_span)
    have himg_mem : (fun k ↦ w (eFull.symm k)) ∈
        (codeSpan (ZMod q) S₁ : Set (Fin ((q ^ (r + 1) - 1) / (q - 1)) → ZMod q)) := by
      rw [codeSpan_def, hS₁_eq]
      let φ := LinearEquiv.funCongrLeft (ZMod q) (ZMod q) eFull.symm
      have hmap : Submodule.span (ZMod q) ((fun v k ↦ v (eFull.symm k)) '' mollardCode τ₁) =
          (codeSpan (ZMod q) (mollardCode τ₁)).map φ.toLinearMap := by
        rw [codeSpan_def, LinearMap.map_span]; rfl
      rw [SetLike.mem_coe, hmap]; exact ⟨w, hw, rfl⟩
    rw [hlin, hS₁_eq] at himg_mem
    obtain ⟨w', hw', hw_eq⟩ := himg_mem
    have hww' : w' = w := funext fun x ↦ by
      simpa using congrFun hw_eq (eFull x)
    rwa [← hww']
  exact ⟨S₀, S₁, hp₀, hperf₀, hrk₀', hp₁, hperf₁, hrk₁, hne, hnonlin⟩

/-- Concrete ternary instantiation at `q = 3, r = 2` (`length = 13`): there exist propelinear
`1`-perfect ternary codes `S₁₀, S₁₂ : Set (Fin 13 → ZMod 3)` of distinct ranks `10` (linear) and
`12` (genuinely nonlinear, strictly smaller than its linear span). -/
theorem ternary_length_thirteen_ranks_ten_and_twelve :
    ∃ S₁₀ S₁₂ : Set (Fin 13 → ZMod 3),
      IsPropelinear S₁₀ ∧ TauCeti.IsPerfectCode S₁₀ 1 ∧ codeRank (ZMod 3) S₁₀ = 10 ∧
      IsPropelinear S₁₂ ∧ TauCeti.IsPerfectCode S₁₂ 1 ∧ codeRank (ZMod 3) S₁₂ = 12 ∧
      S₁₀ ≠ S₁₂ ∧ (codeSpan (ZMod 3) S₁₂ : Set (Fin 13 → ZMod 3)) ≠ S₁₂ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact exists_nonlinear_propelinear_perfect_code (q := 3) (r := 2) (by omega) (by omega)

/-- Concrete ternary instantiation at `q = 3, r = 4` (`length = 121`): there exist propelinear
`1`-perfect ternary codes in `Fin 121 → ZMod 3` realizing all three ranks `116`, `118`, and
`120`. -/
theorem ternary_length_121_three_distinct_ranks :
    ∃ S₁₁₆ S₁₁₈ S₁₂₀ : Set (Fin 121 → ZMod 3),
      IsPropelinear S₁₁₆ ∧ TauCeti.IsPerfectCode S₁₁₆ 1 ∧ codeRank (ZMod 3) S₁₁₆ = 116 ∧
      IsPropelinear S₁₁₈ ∧ TauCeti.IsPerfectCode S₁₁₈ 1 ∧ codeRank (ZMod 3) S₁₁₈ = 118 ∧
      IsPropelinear S₁₂₀ ∧ TauCeti.IsPerfectCode S₁₂₀ 1 ∧ codeRank (ZMod 3) S₁₂₀ = 120 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨S₁₁₆, hp₀, hperf₀, hrk₀⟩ :=
    exists_propelinear_perfect_code_of_rank (q := 3) (r := 4) (i := 0) (by omega) (by omega)
  obtain ⟨S₁₁₈, hp₁, hperf₁, hrk₁⟩ :=
    exists_propelinear_perfect_code_of_rank (q := 3) (r := 4) (i := 1) (by omega) (by omega)
  obtain ⟨S₁₂₀, hp₂, hperf₂, hrk₂⟩ :=
    exists_propelinear_perfect_code_of_rank (q := 3) (r := 4) (i := 2) (by omega) (by omega)
  exact ⟨S₁₁₆, S₁₁₈, S₁₂₀, hp₀, hperf₀, hrk₀, hp₁, hperf₁, hrk₁, hp₂, hperf₂, hrk₂⟩

end InfiniteSeries

end Papers.arxiv_2112_08659
