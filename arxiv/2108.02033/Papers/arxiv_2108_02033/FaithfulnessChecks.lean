module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Korban, Serap Sahinkaya, Deniz
   Ustun, "Reversible $G^k$-Codes with Applications to DNA Codes", arXiv:2108.02033 (v1),
   https://arxiv.org/abs/2108.02033. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2108_02033.ExampleD4

/-!
# Non-Vacuity Witnesses and Direct Predicate Counterexamples

This module complements `Papers.arxiv_2108_02033.ExampleD4` with direct reversibility and
non-abelian non-vacuity witnesses for Theorems 3.2 and 3.3, as well as direct predicate-level
counterexamples for the three source statement clarifications documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2108_02033.exampleD4LinearCode_reversible`,
  `Papers.arxiv_2108_02033.exampleD4DnaCode_reversible`,
  `Papers.arxiv_2108_02033.dihedral6_bkStar_reversible_witness`: non-vacuity and reversibility
  witnesses for Theorems 3.2 and 3.3 (including non-abelian $D_6$).
* `Papers.arxiv_2108_02033.exampleD4_not_satisfiesRevCompConstraint`: direct refutation of
  `SatisfiesRevCompConstraint` on both the $256$-word code (Table 10) and the $224$-word
  constant-GC subcode (Table 11) in Example 4.1 (`main.tex`, lines 548 and 605).
* `Papers.arxiv_2108_02033.gkBlockCode_not_full_product_invariant`: direct counterexample
  showing that $B_k(v)$ itself need not be invariant under the full direct product $G^k$
  (Theorem 2.8, `main.tex`, lines 222--226).
* `Papers.arxiv_2108_02033.principal_orthogonal_counterexample_not_principal`: direct
  counterexample on `groupMatrixRingCode` and `matrixCodeTransposeOrthogonal` showing that
  $C_1(v)^{\perp_T}$ need not equal $C_1(w)$ for any $w$ (Theorem 2.5, `main.tex`,
  lines 207--209).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_02033

open Finset Matrix MonoidAlgebra TauCeti

/-- Direct reversibility of `exampleD4LinearCode` as an instance of Theorem 3.2. -/
theorem exampleD4LinearCode_reversible :
    ∀ c ∈ exampleD4LinearCode, reverseWord c ∈ exampleD4LinearCode := by
  have h8 : 8 = (2 * 2) * (2 * 1) := by decide
  let e : Fin 8 ≃ Fin ((2 * 2) * (2 * 1)) := finCongr h8
  let φ : (Fin ((2 * 2) * (2 * 1)) → F4) ≃ₗ[F4] (Fin 8 → F4) :=
    LinearEquiv.funCongrLeft F4 F4 e
  have hφ : ∀ x j, φ x j = x (e j) := fun _ _ => rfl
  have hEq : exampleD4LinearCode =
      (Submodule.span F4 (Set.range (dihedralGeneratorMatrix 2 1 exampleD4Elements).row)).map
        φ.toLinearMap := by
    apply le_antisymm
    · rw [exampleD4LinearCode_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_map]
      refine ⟨(dihedralGeneratorMatrix 2 1 exampleD4Elements).row (e i),
        Submodule.subset_span ⟨e i, rfl⟩, ?_⟩
      ext j
      change (dihedralGeneratorMatrix 2 1 exampleD4Elements).row (e i) (e j) =
        exampleD4GeneratorMatrix.row i j
      rw [Matrix.row_apply, Matrix.row_apply, exampleD4GeneratorMatrix_def, Matrix.submatrix_apply]
    · rw [Submodule.map_span_le]
      rintro _ ⟨i, rfl⟩
      rw [exampleD4LinearCode_def]
      refine Submodule.subset_span ⟨e.symm i, ?_⟩
      ext j
      change exampleD4GeneratorMatrix.row (e.symm i) j =
        (dihedralGeneratorMatrix 2 1 exampleD4Elements).row i (e j)
      rw [Matrix.row_apply, exampleD4GeneratorMatrix_def, Matrix.submatrix_apply, Matrix.row_apply]
      have h1 : finCongr (by decide : 8 = (2 * 2) * (2 * 1)) (e.symm i) = i := e.apply_symm_apply i
      have h2 : finCongr (by decide : 8 = (2 * 2) * (2 * 1)) j = e j := rfl
      rw [h1, h2]
  intro c hc
  rw [hEq, Submodule.mem_map] at hc ⊢
  obtain ⟨c', hc', rfl⟩ := hc
  refine ⟨reverseWord c', dihedralGeneratorCode_reversible 2 1 exampleD4Elements c' hc', ?_⟩
  ext j
  calc
    (φ.toLinearMap (reverseWord c')) j = reverseWord c' (e j) := hφ _ _
    _ = c' (Fin.rev (e j)) := reverseWord_apply c' (e j)
    _ = c' (e (Fin.rev j)) := by
      congr 1
    _ = reverseWord (φ.toLinearMap c') j := (reverseWord_apply (φ.toLinearMap c') j).symm

/-- Direct reversibility of `exampleD4DnaCode` as an instance of Theorem 3.3. -/
theorem exampleD4DnaCode_reversible :
    ∀ x ∈ exampleD4DnaCode, reverseWord x ∈ exampleD4DnaCode := by
  intro x hx
  rw [exampleD4DnaCode_def] at hx ⊢
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨reverseWord c, exampleD4LinearCode_reversible c hc, etaWord_reverseWord c⟩

/-- Non-abelian non-vacuity witness for Theorem 3.2: `bkStar_reversible` instantiated on
non-abelian $D_6$ (`DihedralGroup 3`, order $6$) and $D_4$ (`DihedralGroup 2`, order $4$)
produces a nonzero reversible code. -/
theorem dihedral6_bkStar_reversible_witness :
    let ordG := dihedralFixedOrdering 3
    let ordT : Fin (2 * 3) → IndexTwoInvolutionOrdering (DihedralGroup 2) 2 :=
      fun _ => dihedralFixedOrdering 2
    let v : Fin (2 * 3) → MonoidAlgebra F4 (DihedralGroup 2) :=
      fun _ => MonoidAlgebra.single (.r 0) 1 + MonoidAlgebra.single (.sr 0) f4Omega
    DihedralGroup.r (1 : ZMod 3) * DihedralGroup.sr 0 ≠
        DihedralGroup.sr 0 * DihedralGroup.r 1 ∧
      (∀ c ∈ bkStar ordG.toEquiv (fun i => (ordT i).toEquiv) v,
        reverseWord c ∈ bkStar ordG.toEquiv (fun i => (ordT i).toEquiv) v) ∧
      ∃ c ∈ bkStar ordG.toEquiv (fun i => (ordT i).toEquiv) v, c ≠ 0 := by
  dsimp only
  refine ⟨by decide, bkStar_reversible _ _ _, ?_⟩
  rw [bkStar_def]
  refine ⟨(tauKStar (dihedralFixedOrdering 3).toEquiv
      (fun i => (dihedralFixedOrdering 2).toEquiv)
      (fun _ => MonoidAlgebra.single (.r 0) 1 + MonoidAlgebra.single (.sr 0) f4Omega)).row 0,
    Submodule.subset_span ⟨0, rfl⟩, ?_⟩
  intro h0
  have h00 := congrFun h0 0
  have hzero : finProdFinEquiv ((0 : Fin (2 * 3)), (0 : Fin (2 * 2))) = 0 := by decide
  rw [← hzero, Matrix.row_apply, tauKStar_apply] at h00
  have ht0 : (dihedralFixedOrdering 2).toEquiv 0 = DihedralGroup.r 0 :=
    dihedralFixedOrdering_toEquiv_lt 2 0 (by decide)
  have h1 : (DihedralGroup.r (0 : ZMod 2)) = 1 := DihedralGroup.r_zero
  have hne : DihedralGroup.sr (0 : ZMod 2) ≠ 1 := by decide
  simp only [inv_mul_cancel, ht0, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, h1,
    Finsupp.add_apply, Finsupp.single_apply, Pi.zero_apply, ite_true, hne, ite_false,
    add_zero] at h00
  exact one_ne_zero h00

/-- Refutation of the strict reverse-complement constraint (`SatisfiesRevCompConstraint`) on
both the $256$-word code (Table 10) and the $224$-word constant-GC subcode (Table 11) in
Example 4.1 (line 548 and line 605). -/
theorem exampleD4_not_satisfiesRevCompConstraint :
    ¬ SatisfiesRevCompConstraint exampleD4DnaCode 4 ∧
    ¬ SatisfiesRevCompConstraint exampleD4GcDnaCode 4 := by
  refine ⟨?_, ?_⟩
  · intro hrc
    obtain ⟨x, hx, _, hdist⟩ := errata_exampleD4_revComp_self_pair.2
    have h4 := hrc x hx x hx
    omega
  · intro hrc
    let x : Fin 8 → DnaBase := ![.A, .C, .G, .T, .A, .C, .G, .T]
    have hgc : gcWeight x = 4 := by
      rw [gcWeight_def]
      have hset : {i : Fin 8 | x i = .C ∨ x i = .G} =
          ↑(({1, 2, 5, 6} : Finset (Fin 8)) : Set (Fin 8)) := by
        ext i
        fin_cases i <;> decide
      rw [hset, Set.ncard_coe_finset]
      decide
    have hx_mem : x ∈ exampleD4GcDnaCode := by
      rw [exampleD4GcDnaCode_def]
      exact ⟨acgt_mem_exampleD4DnaCode, hgc⟩
    have hdist : hammingDist (dnaRevComp x) x = 0 := by decide
    have h4 := hrc x hx_mem x hx_mem
    omega

/-- Counterexample directly refuting full $G^k$-product invariance of $B_k(v)$ (Theorem 2.8,
lines 222--226): over $G = D_2$, $k = 2$, and $R = \mathbb{F}_2$, the code $B_2(v)$ for
$v = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix} e + \begin{pmatrix} 0 & 1 \\ 0 & 1
\end{pmatrix} b$ is a quasi-$G$-code of index $2$, yet is not invariant under
$(sr(0), 1) \in G^2$. -/
theorem gkBlockCode_not_full_product_invariant :
    let g := (dihedralFixedOrdering 1).toEquiv
    let v : MonoidAlgebra (Matrix (Fin 2) (Fin 2) (ZMod 2)) (DihedralGroup 1) :=
      MonoidAlgebra.single (.r 0) !![1, 0; 1, 0] +
        MonoidAlgebra.single (.sr 0) !![0, 1; 0, 1]
    ∃ (gTuple : Fin 2 → DihedralGroup 1),
      ∃ y ∈ (gkBlockCodeOnGroup g v).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
          (Equiv.prodComm (Fin 2) (DihedralGroup 1))).toLinearMap,
        (fun q : Fin 2 × DihedralGroup 1 => y (q.1, gTuple q.1 * q.2)) ∉
          (gkBlockCodeOnGroup g v).map
            (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
              (Equiv.prodComm (Fin 2) (DihedralGroup 1))).toLinearMap := by
  dsimp only
  let g := (dihedralFixedOrdering 1).toEquiv
  let v : MonoidAlgebra (Matrix (Fin 2) (Fin 2) (ZMod 2)) (DihedralGroup 1) :=
    MonoidAlgebra.single (.r 0) !![1, 0; 1, 0] +
      MonoidAlgebra.single (.sr 0) !![0, 1; 0, 1]
  have hg_cases : ∀ u : DihedralGroup 1, u = .r 0 ∨ u = .sr 0 := by
    intro u
    rcases u with i | i <;> fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hmem_inv : ∀ x ∈ gkBlockCodeOnGroup g v,
      x (.r 0, 0) = x (.sr 0, 1) ∧ x (.r 0, 1) = x (.sr 0, 0) := by
    intro x hx
    rw [mem_gkBlockCodeOnGroup_iff] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [gkBlockCode_def] at hc
    induction hc using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, rfl⟩ := hy
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r
      change flatBlockHurleyMatrix g v (finProdFinEquiv (i₁, i₂))
          (finProdFinEquiv (g.symm (.r 0), 0)) =
        flatBlockHurleyMatrix g v (finProdFinEquiv (i₁, i₂))
          (finProdFinEquiv (g.symm (.sr 0), 1)) ∧
        flatBlockHurleyMatrix g v (finProdFinEquiv (i₁, i₂))
          (finProdFinEquiv (g.symm (.r 0), 1)) =
        flatBlockHurleyMatrix g v (finProdFinEquiv (i₁, i₂))
          (finProdFinEquiv (g.symm (.sr 0), 0))
      simp only [flatBlockHurleyMatrix_apply, g.apply_symm_apply]
      have hne1 : DihedralGroup.sr (0 : ZMod 1) ≠ 1 := by decide
      have hne2 : (1 : DihedralGroup 1) ≠ DihedralGroup.sr 0 := hne1.symm
      have hi1 : g i₁ = .r 0 ∨ g i₁ = .sr 0 := hg_cases (g i₁)
      rcases hi1 with hi | hi <;> rw [hi] <;> fin_cases i₂ <;>
        (simp only [v, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
          Finsupp.add_apply, Finsupp.single_apply, Matrix.add_apply, DihedralGroup.r_zero,
          inv_one, mul_one, one_mul, hne1, hne2, ite_true, ite_false]
         decide)
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Pi.add_apply] at ha hb ⊢
      exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
    | smul r a _ ha =>
      simp only [Pi.smul_apply, smul_eq_mul] at ha ⊢
      exact ⟨by rw [ha.1], by rw [ha.2]⟩
  let row0 : Fin (2 * 2) → ZMod 2 :=
    (flatBlockHurleyMatrix g v).row (finProdFinEquiv (0, 0))
  let x₀ : DihedralGroup 1 × Fin 2 → ZMod 2 :=
    fun p => row0 (finProdFinEquiv (g.symm p.1, p.2))
  have hx₀_mem : x₀ ∈ gkBlockCodeOnGroup g v := by
    rw [mem_gkBlockCodeOnGroup_iff]
    exact ⟨row0, by rw [gkBlockCode_def]; exact Submodule.subset_span ⟨finProdFinEquiv (0, 0), rfl⟩,
      rfl⟩
  have hg0 : g 0 = .r 0 := dihedralFixedOrdering_toEquiv_lt 1 0 (by decide)
  have hx₀_r0 : x₀ (.r 0, 0) = 1 := by
    change flatBlockHurleyMatrix g v (finProdFinEquiv (0, 0))
      (finProdFinEquiv (g.symm (.r 0), 0)) = 1
    rw [flatBlockHurleyMatrix_apply, g.apply_symm_apply, hg0]
    have hr0 : (DihedralGroup.r (0 : ZMod 1))⁻¹ * DihedralGroup.r 0 = .r 0 := by decide
    have hne : (DihedralGroup.sr (0 : ZMod 1)) ≠ .r 0 := by decide
    simp only [v, hr0, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_apply, ite_true, hne, ite_false, Matrix.add_apply,
      Matrix.zero_apply, add_zero]
    rfl
  have hx₀_sr1 : x₀ (.sr 0, 1) = 1 := (hmem_inv x₀ hx₀_mem).1 ▸ hx₀_r0
  have hx₀_sr0 : x₀ (.sr 0, 0) = 0 := by
    change flatBlockHurleyMatrix g v (finProdFinEquiv (0, 0))
      (finProdFinEquiv (g.symm (.sr 0), 0)) = 0
    rw [flatBlockHurleyMatrix_apply, g.apply_symm_apply, hg0]
    have hsr : (DihedralGroup.r (0 : ZMod 1))⁻¹ * DihedralGroup.sr 0 = .sr 0 := by decide
    have hne : (DihedralGroup.r (0 : ZMod 1)) ≠ .sr 0 := by decide
    simp only [v, hsr, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_apply, hne, ite_false, ite_true, Matrix.add_apply,
      Matrix.zero_apply, zero_add]
    rfl
  refine ⟨![.sr 0, .r 0], fun q => x₀ (q.2, q.1),
    Submodule.mem_map.mpr ⟨x₀, hx₀_mem, rfl⟩, ?_⟩
  rw [Submodule.mem_map]
  rintro ⟨x₁, hx₁, hEq⟩
  have hinv := (hmem_inv x₁ hx₁).1
  have h0 : x₁ (.r 0, 0) = 0 := by
    have h := congrFun hEq (0, .r 0)
    dsimp only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, Function.comp_apply,
      Equiv.prodComm_apply, Matrix.cons_val_zero] at h
    have hmul : DihedralGroup.sr (0 : ZMod 1) * DihedralGroup.r 0 = DihedralGroup.sr 0 := by
      decide
    rw [hmul] at h
    exact h.trans hx₀_sr0
  have h1 : x₁ (.sr 0, 1) = 1 := by
    have h := congrFun hEq (1, .sr 0)
    dsimp only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, Function.comp_apply,
      Equiv.prodComm_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    have hmul : DihedralGroup.r (0 : ZMod 1) * DihedralGroup.sr 0 = DihedralGroup.sr 0 := by
      decide
    rw [hmul] at h
    exact h.trans hx₀_sr1
  exact zero_ne_one (h0.symm.trans (hinv.trans h1))

/-- Direct counterexample to Theorem 2.5 (lines 207--209) on `groupMatrixRingCode` and
`matrixCodeTransposeOrthogonal`: for $G = D_4$, $k = 1$, and $R = \mathbb{F}_2$, the
all-ones element $v$ has transpose-orthogonal of cardinality $8$ (dimension $3$), whereas no
single element $w \in M_1(\mathbb{F}_2) D_4$ satisfies $C_1(v)^{\perp_T} = C_1(w)$. -/
theorem principal_orthogonal_counterexample_not_principal :
    let g := (dihedralFixedOrdering 2).toEquiv
    let v : MonoidAlgebra (Matrix (Fin 1) (Fin 1) (ZMod 2)) (DihedralGroup 2) :=
      ∑ i : Fin 4, MonoidAlgebra.single (g i) (Matrix.of fun _ _ => 1)
    Nat.card (matrixCodeTransposeOrthogonal (groupMatrixRingCode g v)) = 8 ∧
    ∀ w : MonoidAlgebra (Matrix (Fin 1) (Fin 1) (ZMod 2)) (DihedralGroup 2),
      matrixCodeTransposeOrthogonal (groupMatrixRingCode g v) ≠ groupMatrixRingCode g w := by
  dsimp only
  let g := (dihedralFixedOrdering 2).toEquiv
  let oneMat : Matrix (Fin 1) (Fin 1) (ZMod 2) := Matrix.of fun _ _ => 1
  let v : MonoidAlgebra (Matrix (Fin 1) (Fin 1) (ZMod 2)) (DihedralGroup 2) :=
    ∑ i : Fin 4, MonoidAlgebra.single (g i) oneMat
  have hvcoeff : ∀ x : DihedralGroup 2, v.coeff x = oneMat := by
    intro x
    obtain ⟨k, rfl⟩ := g.surjective x
    dsimp only [v]
    rw [Fin.sum_univ_four]
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_apply, g.injective.eq_iff]
    fin_cases k <;> simp
  have horth_iff : ∀ B : Fin 4 → Matrix (Fin 1) (Fin 1) (ZMod 2),
      B ∈ matrixCodeTransposeOrthogonal (groupMatrixRingCode g v) ↔
        ∑ i : Fin 4, B i 0 0 = 0 := by
    intro B
    rw [mem_matrixCodeTransposeOrthogonal_iff]
    constructor
    · intro hB
      have hrow0 : (blockHurleyMatrix g v).row 0 ∈ groupMatrixRingCode g v := by
        rw [groupMatrixRingCode_def]
        exact Submodule.subset_span ⟨0, rfl⟩
      have h0 := hB _ hrow0
      have hentry := congrFun (congrFun h0 0) 0
      simp only [Matrix.zero_apply, Matrix.sum_apply] at hentry
      rw [← hentry]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.row_apply, blockHurleyMatrix_apply, hvcoeff, oneMat, Matrix.mul_apply]
    · intro hsum A hA
      rw [groupMatrixRingCode_def, Submodule.mem_span_range_iff_exists_fun] at hA
      obtain ⟨a, rfl⟩ := hA
      ext r c
      obtain rfl : r = 0 := Subsingleton.elim r 0
      obtain rfl : c = 0 := Subsingleton.elim c 0
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
        blockHurleyMatrix_apply, hvcoeff, Matrix.sum_apply, Matrix.mul_apply,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Matrix.transpose_apply, Matrix.zero_apply, oneMat, Matrix.of_apply, mul_one]
      rw [← Finset.mul_sum, hsum, mul_zero]
  let eMat : (Fin 4 → Matrix (Fin 1) (Fin 1) (ZMod 2)) ≃ (Fin 4 → ZMod 2) :=
    { toFun := fun B i => B i 0 0
      invFun := fun b i => Matrix.of fun _ _ => b i
      left_inv := fun B => by
        ext i r c
        obtain rfl : r = 0 := Subsingleton.elim r 0
        obtain rfl : c = 0 := Subsingleton.elim c 0
        rfl
      right_inv := fun b => rfl }
  have heMat : ∀ B i, eMat B i = B i 0 0 := fun _ _ => rfl
  have heMat_symm : ∀ b i r c, eMat.symm b i r c = b i := fun _ _ _ _ => rfl
  have hcard_orth : Nat.card (matrixCodeTransposeOrthogonal (groupMatrixRingCode g v)) = 8 := by
    let S : Finset (Fin 4 → ZMod 2) :=
      Finset.univ.filter fun b : Fin 4 → ZMod 2 => ∑ i : Fin 4, b i = 0
    have hbij : (matrixCodeTransposeOrthogonal (groupMatrixRingCode g v) :
        Set (Fin 4 → Matrix (Fin 1) (Fin 1) (ZMod 2))) ≃ (S : Set (Fin 4 → ZMod 2)) :=
      { toFun := fun ⟨B, hB⟩ => ⟨eMat B, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (horth_iff B).mp hB⟩)⟩
        invFun := fun ⟨b, hb⟩ => ⟨eMat.symm b, (horth_iff _).mpr
          (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2⟩
        left_inv := fun ⟨B, _⟩ => Subtype.ext (eMat.left_inv B)
        right_inv := fun ⟨b, _⟩ => Subtype.ext (eMat.right_inv b) }
    change Nat.card (matrixCodeTransposeOrthogonal (groupMatrixRingCode g v) :
      Set (Fin 4 → Matrix (Fin 1) (Fin 1) (ZMod 2))) = 8
    rw [Nat.card_congr hbij, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  refine ⟨hcard_orth, ?_⟩
  intro w hw
  let w' : MonoidAlgebra (ZMod 2) (DihedralGroup 2) :=
    ∑ i : Fin 4, MonoidAlgebra.single (g i) (w.coeff (g i) 0 0)
  have hw'c : ∀ x : DihedralGroup 2, w'.coeff x = w.coeff x 0 0 := by
    intro x
    obtain ⟨k, rfl⟩ := g.surjective x
    dsimp only [w']
    rw [Fin.sum_univ_four]
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_apply, g.injective.eq_iff]
    fin_cases k <;> simp
  have hcard_w : Nat.card (groupMatrixRingCode g w) = Nat.card (groupCode g w') := by
    have hbij : (groupMatrixRingCode g w :
        Set (Fin 4 → Matrix (Fin 1) (Fin 1) (ZMod 2))) ≃
        (groupCode g w' : Set (Fin 4 → ZMod 2)) :=
      { toFun := fun ⟨c, hc⟩ => ⟨eMat c, by
          rw [SetLike.mem_coe, groupCode_def, Submodule.mem_span_range_iff_exists_fun]
          rw [SetLike.mem_coe, groupMatrixRingCode_def,
            Submodule.mem_span_range_iff_exists_fun] at hc
          obtain ⟨a, rfl⟩ := hc
          refine ⟨fun i => a i 0 0, ?_⟩
          ext j
          rw [heMat]
          simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.row_apply,
            smul_eq_mul, blockHurleyMatrix_apply, hurleyMatrix_apply, Matrix.mul_apply,
            Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hw'c]⟩
        invFun := fun ⟨c, hc⟩ => ⟨eMat.symm c, by
          rw [SetLike.mem_coe, groupMatrixRingCode_def,
            Submodule.mem_span_range_iff_exists_fun]
          rw [SetLike.mem_coe, groupCode_def, Submodule.mem_span_range_iff_exists_fun] at hc
          obtain ⟨a, rfl⟩ := hc
          refine ⟨fun i => Matrix.of fun _ _ => a i, ?_⟩
          ext j r col
          obtain rfl : r = 0 := Subsingleton.elim r 0
          obtain rfl : col = 0 := Subsingleton.elim col 0
          rw [heMat_symm]
          simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.row_apply,
            smul_eq_mul, blockHurleyMatrix_apply, hurleyMatrix_apply, Matrix.of_apply,
            Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
            Finset.sum_singleton]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hw'c]⟩
        left_inv := fun ⟨c, _⟩ => Subtype.ext (eMat.left_inv c)
        right_inv := fun ⟨c, _⟩ => Subtype.ext (eMat.right_inv c) }
    change Nat.card (groupMatrixRingCode g w :
      Set (Fin 4 → Matrix (Fin 1) (Fin 1) (ZMod 2))) =
      Nat.card (groupCode g w' : Set (Fin 4 → ZMod 2))
    exact Nat.card_congr hbij
  have hpow : Nat.card (groupCode g w') = 2 ^ Module.finrank (ZMod 2) (groupCode g w') := by
    rw [Nat.card_congr (Module.finBasis (ZMod 2) (groupCode g w')).repr.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_finsupp, Fintype.card_fin, ZMod.card]
  have hdim_eq : Module.finrank (ZMod 2) (groupCode g w') = 3 := by
    have h2 : 2 ^ Module.finrank (ZMod 2) (groupCode g w') = 2 ^ 3 := by
      rw [← hpow, ← hcard_w, ← hw, hcard_orth]
      norm_num
    exact Nat.pow_right_injective (by omega) h2
  exact errata_principal_orthogonal_counterexample.2 w' hdim_eq

end Papers.arxiv_2108_02033
