module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Muranov, Anna Szczepkowska, Vladimir
   Vershinin, "Path homology of directed hypergraphs", arXiv:2109.09842,
   https://arxiv.org/abs/2109.09842. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Digraph.BoxProduct
public import Papers.arxiv_2109_09842.PathComplex

/-!
# Path-Complex Homotopy Invariance, Contractibility of $\Pi_V$, and Loopless Digraphs

This module builds on `Papers.arxiv_2109_09842.PathComplex` to establish:

1. The prism homotopy operator `allPrism` / `regPrism` on regular path chains, proving invariance
   of regular path homology under cylinder homotopies and homotopy equivalences (Grigor'yan,
   Jimenez, Muranov, and Yau (2019), used throughout Section 3 of `arXiv:2109.09842v1`), and
   contractibility of the complete path complex $\Pi_V$;
2. The category $\mathcal{D}$ of loopless digraphs (`LooplessDigraphCat`), the path-complex
   functor $\mathfrak{D} : \mathcal{D} \to \mathcal{P}$ (`digraphPathComplexFunctor`), and
   digraph homotopy invariance on `Digraph.boxProd _ (Digraph.orientedPath 2)`, under standard
   Lean axioms.

## Main declarations

- `Papers.arxiv_2109_09842.allPrism`, `Papers.arxiv_2109_09842.regPrism`,
  `Papers.arxiv_2109_09842.pathHomologyMap_inlCylinder_eq_inrCylinder`,
  `Papers.arxiv_2109_09842.pathHomologyMap_eq_of_cylinderHom`,
  `Papers.arxiv_2109_09842.pathHomologyMap_eq_of_homotopic`,
  `Papers.arxiv_2109_09842.pathHomologyIso_of_homotopyEquiv`,
  `Papers.arxiv_2109_09842.pathHomology_fullPathComplex_zero`,
  `Papers.arxiv_2109_09842.subsingleton_pathHomology_fullPathComplex_succ`
- `Papers.arxiv_2109_09842.DigraphMap`, `Papers.arxiv_2109_09842.LooplessDigraphCat`,
  `Papers.arxiv_2109_09842.digraphPathComplex`,
  `Papers.arxiv_2109_09842.digraphPathComplexFunctor`,
  `Papers.arxiv_2109_09842.DigraphOneStepHomotopic`,
  `Papers.arxiv_2109_09842.DigraphHomotopic`,
  `Papers.arxiv_2109_09842.DigraphHomotopyEquiv`,
  `Papers.arxiv_2109_09842.digraphPathHomologyIso_of_homotopyEquiv`

## Source correspondence

- `arXiv:2109.09842v1` (`main.tex`, Sections 2–3):
  - Path-complex homotopy invariance and contractibility of $\Pi_V$ (``,
    ``): `allPrism`, `regPrism`, `pathHomologyMap_eq_of_homotopic`,
    `pathHomologyIso_of_homotopyEquiv`, `pathHomology_fullPathComplex_zero`,
    `subsingleton_pathHomology_fullPathComplex_succ`.
  - Digraph category $\mathcal{D}$, functor $\mathfrak{D}$, box product, and digraph homotopy
    invariance (``, ``, ``): `DigraphMap`,
    `LooplessDigraphCat`, `digraphPathComplex`, `digraphPathComplexFunctor`,
    `DigraphOneStepHomotopic`, `DigraphHomotopic`, `DigraphHomotopyEquiv`,
    `digraphPathHomologyIso_of_homotopyEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Set

namespace Papers.arxiv_2109_09842

universe u v

/-! ## 1. Prism Homotopy, Homotopy Invariance of Path Homology, and Contractibility of $\Pi_V$ -/

section PrismHomotopy

/-- The prism homotopy operator
$L_n : \Lambda_n(V; R) \to \Lambda_{n + 1}(V \times \mathrm{Fin}\,2; R)$
sending a path $p$ to $\sum_{k=0}^n (-1)^k q_k^{\#}$. -/
noncomputable def allPrism (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    AllChain R V n →ₗ[R] AllChain R (V × Fin 2) (n + 1) :=
  Finsupp.lsum R fun p ↦
    { toFun := fun r ↦
        ∑ k : Fin (n + 1), ((-1 : R) ^ (k : ℕ) * r) • Finsupp.single (prismPath k p) 1
      map_add' := fun a b ↦ by simp only [mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c r ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.smul_sum, smul_smul, mul_left_comm] }

@[simp] theorem allPrism_single (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (p : Fin (n + 1) → V) (r : R) :
    allPrism R V n (Finsupp.single p r) =
      ∑ k : Fin (n + 1), ((-1 : R) ^ (k : ℕ) * r) • Finsupp.single (prismPath k p) 1 := by
  simp [allPrism]

private lemma facePath_prismPath_lt {V : Type*} {n : ℕ} (q : Fin (n + 3)) (k : Fin (n + 2))
    (p : Fin (n + 2) → V) (hq : q < k.castSucc) :
    facePath q (prismPath k p) =
      prismPath ⟨k.1 - 1, by
          have : q.1 < k.1 := Fin.lt_def.mp hq
          have : k.1 < n + 2 := k.isLt
          omega⟩
        (facePath ⟨q.1, by
          have : q.1 < k.1 := Fin.lt_def.mp hq
          have : k.1 < n + 2 := k.isLt
          omega⟩ p) := by
  have hq_lt : q.1 < k.1 := Fin.lt_def.mp hq
  have hk_lt : k.1 < n + 2 := k.isLt
  have hk_pos : 0 < k.1 := by omega
  let k' : Fin (n + 1) := ⟨k.1 - 1, by omega⟩
  let q' : Fin (n + 2) := ⟨q.1, by omega⟩
  change facePath q (prismPath k p) = prismPath k' (facePath q' p)
  ext i
  · simp only [facePath_apply]
    by_cases hiq : i.1 < q.1
    · have hlt_q : i.castSucc < q := Fin.lt_def.mpr (by simpa using hiq)
      have hsucc_eq : (q.succAbove i).1 = i.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt_q]; rfl
      have h1 : (q.succAbove i).1 ≤ k.1 := by rw [hsucc_eq]; omega
      have h2 : i.1 ≤ k'.1 := by dsimp [k']; omega
      rw [prismPath_apply_le _ _ h1, prismPath_apply_le _ _ h2]
      refine congrArg p (Fin.ext ?_)
      let i₀ : Fin (n + 1) := ⟨i.1, by have := i.isLt; omega⟩
      have hlt_q' : i₀.castSucc < q' := Fin.lt_def.mpr (by simpa [q', i₀] using hiq)
      have hsub : (q'.succAbove i₀).1 = i.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt_q']; rfl
      have hcongr : q'.succAbove ⟨i.1, by have := i.isLt; omega⟩ = q'.succAbove i₀ := rfl
      rw [hcongr, hsub]
      exact hsucc_eq
    · have hiq_ge : q.1 ≤ i.1 := by omega
      have hle_q : q ≤ i.castSucc := Fin.le_def.mpr (by simpa using hiq_ge)
      have hsucc_eq : (q.succAbove i).1 = i.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle_q]; rfl
      by_cases hik : i.1 ≤ k'.1
      · have h1 : (q.succAbove i).1 ≤ k.1 := by rw [hsucc_eq]; dsimp [k'] at hik; omega
        rw [prismPath_apply_le _ _ h1, prismPath_apply_le _ _ hik]
        refine congrArg p (Fin.ext ?_)
        let i₀ : Fin (n + 1) := ⟨i.1, by have := i.isLt; omega⟩
        have hle_q' : q' ≤ i₀.castSucc := Fin.le_def.mpr (by simpa [q', i₀] using hiq_ge)
        have hsub : (q'.succAbove i₀).1 = i.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ hle_q']; rfl
        have hcongr : q'.succAbove ⟨i.1, by have := i.isLt; omega⟩ = q'.succAbove i₀ := rfl
        rw [hcongr, hsub]
        exact hsucc_eq
      · have hk_le_i : k'.1 < i.1 := Nat.lt_of_not_le hik
        have hi_pos : 0 < i.1 := by omega
        have hk_lt_succ : k.1 < (q.succAbove i).1 := by
          rw [hsucc_eq]; dsimp [k'] at hk_le_i; omega
        rw [prismPath_apply_gt _ _ hk_lt_succ, prismPath_apply_gt _ _ hk_le_i]
        refine congrArg p (Fin.ext ?_)
        let i' : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
        have hle_q' : q' ≤ i'.castSucc := Fin.le_def.mpr (by simp [q', i']; omega)
        have hsub : (q'.succAbove i').1 = (i.1 - 1) + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ hle_q']; rfl
        have hval : (⟨(q.succAbove i).1 - 1, by
            have := (q.succAbove i).isLt; omega⟩ : Fin (n + 2)).1 = (q.succAbove i).1 - 1 := rfl
        have hcongr : q'.succAbove ⟨i.1 - 1, by have := i.isLt; omega⟩ = q'.succAbove i' := rfl
        rw [hval, hcongr, hsucc_eq, hsub]
        omega
  · simp only [facePath_apply]
    by_cases hiq : i.1 < q.1
    · have hlt_q : i.castSucc < q := Fin.lt_def.mpr (by simpa using hiq)
      have hsucc_eq : (q.succAbove i).1 = i.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt_q]; rfl
      rw [prismPath_apply_le _ _ (by rw [hsucc_eq]; omega),
        prismPath_apply_le _ _ (by dsimp [k']; omega)]
    · have hiq_ge : q.1 ≤ i.1 := by omega
      have hle_q : q ≤ i.castSucc := Fin.le_def.mpr (by simpa using hiq_ge)
      have hsucc_eq : (q.succAbove i).1 = i.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle_q]; rfl
      by_cases hik : i.1 ≤ k'.1
      · have h1 : (q.succAbove i).1 ≤ k.1 := by rw [hsucc_eq]; dsimp [k'] at hik; omega
        rw [prismPath_apply_le _ _ h1, prismPath_apply_le _ _ hik]
      · have hk_le_i : k'.1 < i.1 := Nat.lt_of_not_le hik
        have h1 : k.1 < (q.succAbove i).1 := by
          rw [hsucc_eq]; dsimp [k'] at hk_le_i; omega
        rw [prismPath_apply_gt _ _ h1, prismPath_apply_gt _ _ hk_le_i]

private lemma facePath_prismPath_gt {V : Type*} {n : ℕ} (q : Fin (n + 3)) (k : Fin (n + 2))
    (p : Fin (n + 2) → V) (hq : k.succ < q) :
    facePath q (prismPath k p) =
      prismPath ⟨k.1, by
          have hq_ge : k.1 + 1 < q.1 := by simpa [Fin.lt_def] using hq
          have := q.isLt
          omega⟩
        (facePath ⟨q.1 - 1, by have := q.isLt; omega⟩ p) := by
  have hq_ge : k.1 + 1 < q.1 := by simpa [Fin.lt_def] using hq
  let k' : Fin (n + 1) := ⟨k.1, by have := q.isLt; omega⟩
  let q' : Fin (n + 2) := ⟨q.1 - 1, by have := q.isLt; omega⟩
  change facePath q (prismPath k p) = prismPath k' (facePath q' p)
  ext i
  · simp only [facePath_apply]
    by_cases hiq : i.1 < q.1
    · have hlt_q : i.castSucc < q := Fin.lt_def.mpr (by simpa using hiq)
      have hsucc_eq : (q.succAbove i).1 = i.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt_q]; rfl
      by_cases hik : i.1 ≤ k.1
      · rw [prismPath_apply_le _ _ (by rw [hsucc_eq]; exact hik),
          prismPath_apply_le _ _ (by dsimp [k']; exact hik)]
        refine congrArg p (Fin.ext ?_)
        let i₀ : Fin (n + 1) := ⟨i.1, by omega⟩
        have hlt_q' : i₀.castSucc < q' := Fin.lt_def.mpr (by simp [q', i₀]; omega)
        have hsub : (q'.succAbove i₀).1 = i.1 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt_q']; rfl
        have hcongr : q'.succAbove ⟨i.1, by omega⟩ = q'.succAbove i₀ := rfl
        rw [hcongr, hsub]
        exact hsucc_eq
      · have hik_gt : k.1 < i.1 := Nat.lt_of_not_le hik
        have h1 : k.1 < (q.succAbove i).1 := by rw [hsucc_eq]; exact hik_gt
        have h2 : k'.1 < i.1 := hik_gt
        rw [prismPath_apply_gt _ _ h1, prismPath_apply_gt _ _ h2]
        refine congrArg p (Fin.ext ?_)
        have hi_pos : 0 < i.1 := by omega
        let i' : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
        have hlt_q' : i'.castSucc < q' := Fin.lt_def.mpr (by simp [q', i']; omega)
        have hsub : (q'.succAbove i').1 = i.1 - 1 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt_q']; rfl
        have hval : (⟨(q.succAbove i).1 - 1, by
            have := (q.succAbove i).isLt; omega⟩ : Fin (n + 2)).1 = (q.succAbove i).1 - 1 := rfl
        have hcongr : q'.succAbove ⟨i.1 - 1, by omega⟩ = q'.succAbove i' := rfl
        rw [hval, hcongr, hsucc_eq, hsub]
    · have hiq_ge : q.1 ≤ i.1 := by omega
      have hle_q : q ≤ i.castSucc := Fin.le_def.mpr (by simpa using hiq_ge)
      have hsucc_eq : (q.succAbove i).1 = i.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle_q]; rfl
      have h1 : k.1 < (q.succAbove i).1 := by rw [hsucc_eq]; omega
      have h2 : k'.1 < i.1 := by dsimp [k']; omega
      rw [prismPath_apply_gt _ _ h1, prismPath_apply_gt _ _ h2]
      refine congrArg p (Fin.ext ?_)
      have hi_pos : 0 < i.1 := by omega
      let i' : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
      have hle_q' : q' ≤ i'.castSucc := Fin.le_def.mpr (by simp [q', i']; omega)
      have hsub : (q'.succAbove i').1 = (i.1 - 1) + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle_q']; rfl
      have hval : (⟨(q.succAbove i).1 - 1, by
          have := (q.succAbove i).isLt; omega⟩ : Fin (n + 2)).1 = (q.succAbove i).1 - 1 := rfl
      have hcongr : q'.succAbove ⟨i.1 - 1, by omega⟩ = q'.succAbove i' := rfl
      rw [hval, hcongr, hsucc_eq, hsub]
      omega
  · simp only [facePath_apply]
    by_cases hiq : i.1 < q.1
    · have hlt_q : i.castSucc < q := Fin.lt_def.mpr (by simpa using hiq)
      have hsucc_eq : (q.succAbove i).1 = i.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt_q]; rfl
      by_cases hik : i.1 ≤ k.1
      · rw [prismPath_apply_le _ _ (by rw [hsucc_eq]; exact hik),
          prismPath_apply_le _ _ (by dsimp [k']; exact hik)]
      · have hik_gt : k.1 < i.1 := Nat.lt_of_not_le hik
        have h1 : k.1 < (q.succAbove i).1 := by rw [hsucc_eq]; exact hik_gt
        have h2 : k'.1 < i.1 := hik_gt
        rw [prismPath_apply_gt _ _ h1, prismPath_apply_gt _ _ h2]
    · have hiq_ge : q.1 ≤ i.1 := by omega
      have hle_q : q ≤ i.castSucc := Fin.le_def.mpr (by simpa using hiq_ge)
      have hsucc_eq : (q.succAbove i).1 = i.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle_q]; rfl
      rw [prismPath_apply_gt _ _ (by rw [hsucc_eq]; omega),
        prismPath_apply_gt _ _ (by dsimp [k']; omega)]

private lemma facePath_prismPath_diag {V : Type*} {n : ℕ} (k : Fin (n + 1))
    (p : Fin (n + 2) → V) :
    facePath k.succ.castSucc (prismPath k.castSucc p) =
      facePath k.succ.castSucc (prismPath k.succ p) := by
  ext i
  · simp only [facePath_apply]
    by_cases hik : i.1 ≤ k.1
    · have hlt : i.castSucc < k.succ.castSucc := Fin.lt_def.mpr (by simp; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      have h1 : (i.castSucc : Fin (n + 3)).1 ≤ (k.castSucc : Fin (n + 2)).1 := by simp [hik]
      have h2 : (i.castSucc : Fin (n + 3)).1 ≤ k.succ.1 := by simp; omega
      rw [prismPath_apply_le _ _ h1, prismPath_apply_le _ _ h2]
    · have hle : k.succ.castSucc ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      have h1 : (k.castSucc : Fin (n + 2)).1 < (i.succ : Fin (n + 3)).1 := by simp; omega
      have h2 : k.succ.1 < (i.succ : Fin (n + 3)).1 := by simp; omega
      rw [prismPath_apply_gt _ _ h1, prismPath_apply_gt _ _ h2]
  · simp only [facePath_apply]
    by_cases hik : i.1 ≤ k.1
    · have hlt : i.castSucc < k.succ.castSucc := Fin.lt_def.mpr (by simp; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      have h1 : (i.castSucc : Fin (n + 3)).1 ≤ (k.castSucc : Fin (n + 2)).1 := by simp [hik]
      have h2 : (i.castSucc : Fin (n + 3)).1 ≤ k.succ.1 := by simp; omega
      rw [prismPath_apply_le _ _ h1, prismPath_apply_le _ _ h2]
    · have hle : k.succ.castSucc ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      have h1 : (k.castSucc : Fin (n + 2)).1 < (i.succ : Fin (n + 3)).1 := by simp; omega
      have h2 : k.succ.1 < (i.succ : Fin (n + 3)).1 := by simp; omega
      rw [prismPath_apply_gt _ _ h1, prismPath_apply_gt _ _ h2]

private lemma facePath_zero_prismPath_zero {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) :
    facePath 0 (prismPath 0 p) = fun i ↦ (p i, (1 : Fin 2)) := by
  ext i
  · simp only [facePath_apply, Fin.succAbove_zero]
    rw [prismPath_apply_gt _ _ (by simp)]
    exact congrArg p (Fin.ext (by simp))
  · simp only [facePath_apply, Fin.succAbove_zero]
    rw [prismPath_apply_gt _ _ (by simp)]

private lemma facePath_last_prismPath_last {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) :
    facePath (Fin.last (n + 1)) (prismPath (Fin.last n) p) = fun i ↦ (p i, (0 : Fin 2)) := by
  ext i
  · simp only [facePath_apply, Fin.succAbove_last]
    rw [prismPath_apply_le _ _ (by simp [Nat.le_of_lt_succ i.isLt])]
    exact congrArg p (Fin.ext rfl)
  · simp only [facePath_apply, Fin.succAbove_last]
    rw [prismPath_apply_le _ _ (by simp [Nat.le_of_lt_succ i.isLt])]

/-- Prism homotopy boundary identity at degree `0`:
$\partial_0 L_0(x) = j_{\bullet}(x) - i_{\bullet}(x)$. -/
theorem allBoundary_allPrism_zero (R : Type*) [CommRing R] (V : Type*) (x : AllChain R V 0) :
    allBoundary R (V × Fin 2) 0 (allPrism R V 0 x) =
      allChainMap R (fun v ↦ (v, (1 : Fin 2))) 0 x -
        allChainMap R (fun v ↦ (v, (0 : Fin 2))) 0 x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add p r l _ _ ih =>
    simp only [map_add, ih]
    rw [allPrism_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, map_smul,
      allBoundary_single_one]
    have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hf0 : facePath (0 : Fin 2) (prismPath (0 : Fin 1) p) = fun i ↦ (p i, (1 : Fin 2)) :=
      facePath_zero_prismPath_zero p
    have hf1 : facePath (1 : Fin 2) (prismPath (0 : Fin 1) p) = fun i ↦ (p i, (0 : Fin 2)) :=
      facePath_last_prismPath_last p
    rw [hfin, Finset.sum_pair (by decide), Fin.val_zero, pow_zero, one_smul,
      Fin.val_one, pow_one, smul_add, smul_smul, Finsupp.smul_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul, mul_one, mul_neg, mul_one, mul_one, hf0, hf1,
      allChainMap_single, allChainMap_single, Finsupp.single_neg]
    have hcomp1 : (fun v ↦ (v, (1 : Fin 2))) ∘ p = fun i ↦ (p i, (1 : Fin 2)) := rfl
    have hcomp0 : (fun v ↦ (v, (0 : Fin 2))) ∘ p = fun i ↦ (p i, (0 : Fin 2)) := rfl
    rw [hcomp1, hcomp0]
    abel

/-- Prism homotopy boundary identity at degree `n + 1`:
$\partial_{n + 1} L_{n + 1}(x) + L_n(\partial_n x) = j_{\bullet}(x) - i_{\bullet}(x)$. -/
theorem allBoundary_allPrism_succ (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (x : AllChain R V (n + 1)) :
    allBoundary R (V × Fin 2) (n + 1) (allPrism R V (n + 1) x) +
        allPrism R V n (allBoundary R V n x) =
      allChainMap R (fun v ↦ (v, (1 : Fin 2))) (n + 1) x -
        allChainMap R (fun v ↦ (v, (0 : Fin 2))) (n + 1) x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add p r l _ _ ih =>
    have hlin : allBoundary R (V × Fin 2) (n + 1)
          (allPrism R V (n + 1) (Finsupp.single p r + l)) +
          allPrism R V n (allBoundary R V n (Finsupp.single p r + l)) =
        (allBoundary R (V × Fin 2) (n + 1) (allPrism R V (n + 1) (Finsupp.single p r)) +
          allPrism R V n (allBoundary R V n (Finsupp.single p r))) +
        (allBoundary R (V × Fin 2) (n + 1) (allPrism R V (n + 1) l) +
          allPrism R V n (allBoundary R V n l)) := by
      simp only [map_add]; abel
    rw [hlin, ih, map_add, map_add]
    have hsingle : allBoundary R (V × Fin 2) (n + 1)
          (allPrism R V (n + 1) (Finsupp.single p r)) +
          allPrism R V n (allBoundary R V n (Finsupp.single p r)) =
        allChainMap R (fun v ↦ (v, (1 : Fin 2))) (n + 1) (Finsupp.single p r) -
          allChainMap R (fun v ↦ (v, (0 : Fin 2))) (n + 1) (Finsupp.single p r) := by
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
        map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [allPrism_single, allBoundary_single_one, allChainMap_single, allChainMap_single]
      simp only [mul_one, map_sum, map_smul, allBoundary_single_one, allPrism_single]
      let f : Fin (n + 2) → Fin (n + 3) → AllChain R (V × Fin 2) (n + 1) :=
        fun k q ↦ ((-1 : R) ^ (k : ℕ) * (-1 : R) ^ (q : ℕ)) •
          Finsupp.single (facePath q (prismPath k p)) (1 : R)
      have hL : (∑ k : Fin (n + 2), (-1 : R) ^ (k : ℕ) •
            ∑ q : Fin (n + 3), (-1 : R) ^ (q : ℕ) •
              Finsupp.single (facePath q (prismPath k p)) (1 : R)) =
          ∑ x : Fin (n + 2) × Fin (n + 3), f x.1 x.2 := by
        simp_rw [Finset.smul_sum, smul_smul]
        exact (Fintype.sum_prod_type (fun x : Fin (n + 2) × Fin (n + 3) ↦ f x.1 x.2)).symm
      rw [hL]
      let S : Finset (Fin (n + 2) × Fin (n + 3)) := Finset.univ
      let P1 : Finset (Fin (n + 2) × Fin (n + 3)) := S.filter fun x ↦ x.2 ≤ x.1.castSucc
      let P2 : Finset (Fin (n + 2) × Fin (n + 3)) := S.filter fun x ↦ x.1.succ = x.2
      let P3 : Finset (Fin (n + 2) × Fin (n + 3)) := S.filter fun x ↦ x.1.succ < x.2
      have h12 : Disjoint P1 P2 := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2
        have h1' : x.2.1 ≤ x.1.1 := by simpa [Fin.le_def] using h1
        have h2' : x.1.1 + 1 = x.2.1 := congrArg Fin.val h2
        omega
      have h13 : Disjoint P1 P3 := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h3
        have h1' : x.2.1 ≤ x.1.1 := by simpa [Fin.le_def] using h1
        have h3' : x.1.1 + 1 < x.2.1 := by simpa [Fin.lt_def] using h3
        omega
      have h23 : Disjoint P2 P3 := by
        rw [Finset.disjoint_filter]
        intro x _ h2 h3
        rw [h2] at h3
        exact lt_irrefl _ h3
      have hunion : P1 ∪ P2 ∪ P3 = S := by
        ext x
        simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim (fun h' ↦ h'.elim And.left And.left) And.left, fun hx ↦ ?_⟩
        rcases lt_trichotomy x.2 x.1.succ with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hx, Fin.le_def.mpr (Nat.le_of_lt_succ (Fin.lt_def.mp hlt))⟩)
        · exact Or.inl (Or.inr ⟨hx, heq.symm⟩)
        · exact Or.inr ⟨hx, hgt⟩
      change ∑ x ∈ S, f x.1 x.2 + _ = _
      rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
        Finset.sum_union h12]
      let P1a : Finset (Fin (n + 2) × Fin (n + 3)) := S.filter fun x ↦ x.2 < x.1.castSucc
      let P1b : Finset (Fin (n + 2) × Fin (n + 3)) := S.filter fun x ↦ x.2 = x.1.castSucc
      have h1ab : Disjoint P1a P1b := by
        rw [Finset.disjoint_filter]; intro x _ ha hb; exact ne_of_lt ha hb
      have hP1 : P1 = P1a ∪ P1b := by
        ext x; simp only [P1, P1a, P1b, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun ⟨hS, hle⟩ ↦ (lt_or_eq_of_le hle).imp (And.intro hS) (And.intro hS),
          fun h ↦ h.elim (fun ⟨hS, hlt⟩ ↦ ⟨hS, hlt.le⟩) (fun ⟨hS, heq⟩ ↦ ⟨hS, heq.le⟩)⟩
      rw [hP1, Finset.sum_union h1ab]
      have hP1b_eq : ∑ x ∈ P1b, f x.1 x.2 = ∑ k : Fin (n + 2), f k k.castSucc := by
        refine Finset.sum_bij (fun x _ ↦ x.1)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ heq ↦ by
            have h1 : x₁.2 = x₁.1.castSucc := (Finset.mem_filter.mp hx₁).2
            have h2 : x₂.2 = x₂.1.castSucc := (Finset.mem_filter.mp hx₂).2
            exact Prod.ext heq (by rw [h1, h2, heq]))
          (fun k _ ↦ ⟨(k, k.castSucc), by simp [P1b, S], rfl⟩)
          (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2])
      have hP2_eq : ∑ x ∈ P2, f x.1 x.2 = ∑ k : Fin (n + 2), f k k.succ := by
        refine Finset.sum_bij (fun x _ ↦ x.1)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ heq ↦ by
            have h1 : x₁.1.succ = x₁.2 := (Finset.mem_filter.mp hx₁).2
            have h2 : x₂.1.succ = x₂.2 := (Finset.mem_filter.mp hx₂).2
            exact Prod.ext heq (by rw [← h1, ← h2, heq]))
          (fun k _ ↦ ⟨(k, k.succ), by simp [P2, S], rfl⟩)
          (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2])
      have hdiag_sum : ∑ k : Fin (n + 2), f k k.castSucc + ∑ k : Fin (n + 2), f k k.succ =
          Finsupp.single (fun i ↦ (p i, (1 : Fin 2))) (1 : R) -
            Finsupp.single (fun i ↦ (p i, (0 : Fin 2))) (1 : R) := by
        rw [Fin.sum_univ_succ (fun k ↦ f k k.castSucc),
          Fin.sum_univ_castSucc (fun k ↦ f k k.succ)]
        have hf0 : f 0 (0 : Fin (n + 2)).castSucc =
            Finsupp.single (fun i ↦ (p i, (1 : Fin 2))) (1 : R) := by
          simp only [f, Fin.val_zero, Fin.val_castSucc, pow_zero, mul_one, one_smul]
          exact congrArg (fun q ↦ Finsupp.single q (1 : R)) (facePath_zero_prismPath_zero p)
        have hflast : f (Fin.last (n + 1)) (Fin.last (n + 1)).succ =
            -Finsupp.single (fun i ↦ (p i, (0 : Fin 2))) (1 : R) := by
          simp only [f]
          have hsign : (-1 : R) ^ ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) *
              (-1 : R) ^ (((Fin.last (n + 1)).succ : Fin (n + 3)) : ℕ) = -1 := by
            rw [Fin.val_last, Fin.val_succ, Fin.val_last, pow_succ (-1 : R) (n + 1)]
            have hsq : (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1) = 1 := by
              rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
            calc (-1 : R) ^ (n + 1) * ((-1 : R) ^ (n + 1) * (-1))
                = ((-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1)) * (-1) := by ring
              _ = -1 := by rw [hsq, one_mul]
          rw [hsign, neg_one_smul]
          have hface : facePath (Fin.last (n + 1)).succ (prismPath (Fin.last (n + 1)) p) =
              fun i ↦ (p i, (0 : Fin 2)) := facePath_last_prismPath_last p
          exact congrArg (fun q ↦ -Finsupp.single q (1 : R)) hface
        have hcancel : ∀ k : Fin (n + 1),
            f k.succ k.succ.castSucc + f k.castSucc k.castSucc.succ = 0 := by
          intro k
          simp only [f]
          have hface : facePath k.succ.castSucc (prismPath k.succ p) =
              facePath k.castSucc.succ (prismPath k.castSucc p) := by
            simpa [Fin.castSucc_succ] using (facePath_prismPath_diag k p).symm
          rw [hface]
          have hsign : (-1 : R) ^ (k.succ : ℕ) * (-1 : R) ^ (k.succ.castSucc : ℕ) =
              -((-1 : R) ^ (k.castSucc : ℕ) * (-1 : R) ^ (k.castSucc.succ : ℕ)) := by
            simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
            ring
          rw [hsign, neg_smul, neg_add_cancel]
        rw [hf0, hflast]
        have hpair : ∑ i : Fin (n + 1), f i.succ i.succ.castSucc +
            ∑ i : Fin (n + 1), f i.castSucc i.castSucc.succ = 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun k _ ↦ hcancel k
        calc (Finsupp.single (fun i ↦ (p i, (1 : Fin 2))) (1 : R) +
                ∑ i : Fin (n + 1), f i.succ i.succ.castSucc) +
              (∑ i : Fin (n + 1), f i.castSucc i.castSucc.succ +
                -Finsupp.single (fun i ↦ (p i, (0 : Fin 2))) (1 : R))
            = Finsupp.single (fun i ↦ (p i, (1 : Fin 2))) (1 : R) +
                (∑ i : Fin (n + 1), f i.succ i.succ.castSucc +
                  ∑ i : Fin (n + 1), f i.castSucc i.castSucc.succ) +
                -Finsupp.single (fun i ↦ (p i, (0 : Fin 2))) (1 : R) := by abel
          _ = Finsupp.single (fun i ↦ (p i, (1 : Fin 2))) (1 : R) -
                Finsupp.single (fun i ↦ (p i, (0 : Fin 2))) (1 : R) := by
              rw [hpair, add_zero, sub_eq_add_neg]
      have hR : (∑ q : Fin (n + 2), (-1 : R) ^ (q : ℕ) •
            ∑ k : Fin (n + 1), (-1 : R) ^ (k : ℕ) •
              Finsupp.single (prismPath k (facePath q p)) (1 : R)) =
          -(∑ x ∈ P1a, f x.1 x.2 + ∑ x ∈ P3, f x.1 x.2) := by
        have hsumR : (∑ q : Fin (n + 2), (-1 : R) ^ (q : ℕ) •
              ∑ k : Fin (n + 1), (-1 : R) ^ (k : ℕ) •
                Finsupp.single (prismPath k (facePath q p)) (1 : R)) =
            ∑ q : Fin (n + 2), ∑ k : Fin (n + 1),
              ((-1 : R) ^ (q : ℕ) * (-1 : R) ^ (k : ℕ)) •
                Finsupp.single (prismPath k (facePath q p)) (1 : R) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul]
        rw [hsumR, ← Fintype.sum_prod_type']
        let R1 : Finset (Fin (n + 2) × Fin (n + 1)) :=
          Finset.univ.filter fun y ↦ y.1.1 ≤ y.2.1
        let R2 : Finset (Fin (n + 2) × Fin (n + 1)) :=
          Finset.univ.filter fun y ↦ y.2.1 < y.1.1
        have hRdisj : Disjoint R1 R2 := by
          rw [Finset.disjoint_filter]; intro y _ h1 h2; omega
        have hRunion : R1 ∪ R2 = Finset.univ := by
          ext y
          simp only [R1, R2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt y.1.1 y.2.1⟩
        rw [← hRunion, Finset.sum_union hRdisj, neg_add]
        congr 1
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun y hy ↦
              (y.2.succ, ⟨y.1.1, by
                have := (Finset.mem_filter.mp hy).2
                have := y.2.isLt
                omega⟩))
            (fun y hy ↦ by
              simp only [P1a, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                Fin.val_castSucc, Fin.val_succ]
              exact Nat.lt_succ_of_le (Finset.mem_filter.mp hy).2)
            (fun y₁ _ y₂ _ heq ↦ by
              have h2 : y₁.2 = y₂.2 := Fin.succ_injective _ (congrArg Prod.fst heq)
              have h1 : y₁.1.1 = y₂.1.1 := congrArg (fun p ↦ p.2.1) heq
              exact Prod.ext (Fin.ext h1) h2)
            (fun x hx ↦ by
              have hlt : x.2.1 < x.1.1 := Fin.lt_def.mp (Finset.mem_filter.mp hx).2
              have hx_pos : 0 < x.1.1 := by omega
              let q : Fin (n + 2) := ⟨x.2.1, by have := x.1.isLt; omega⟩
              let k : Fin (n + 1) := ⟨x.1.1 - 1, by omega⟩
              refine ⟨(q, k), ?_, ?_⟩
              · simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, q, k]
                omega
              · ext <;> simp [q, k, Nat.sub_add_cancel hx_pos])
            (fun y hy ↦ by
              have hle : y.1.1 ≤ y.2.1 := (Finset.mem_filter.mp hy).2
              let k' : Fin (n + 2) := y.2.succ
              let q' : Fin (n + 3) := ⟨y.1.1, by have := y.2.isLt; omega⟩
              have hqlt : q' < k'.castSucc := by
                rw [Fin.lt_def]; simp [q', k']; omega
              have hface := facePath_prismPath_lt q' k' p hqlt
              have hk_eq : (⟨k'.1 - 1, by
                  have h1 : q'.1 < k'.1 := Fin.lt_def.mp hqlt
                  have h2 : k'.1 < n + 2 := k'.isLt
                  omega⟩ : Fin (n + 1)) = y.2 := Fin.ext (by simp [k'])
              have hq_eq : (⟨q'.1, by
                  have h1 : q'.1 < k'.1 := Fin.lt_def.mp hqlt
                  have h2 : k'.1 < n + 2 := k'.isLt
                  omega⟩ : Fin (n + 2)) = y.1 := Fin.ext rfl
              change ((-1 : R) ^ (y.1 : ℕ) * (-1 : R) ^ (y.2 : ℕ)) •
                  Finsupp.single (prismPath y.2 (facePath y.1 p)) 1 =
                -(((-1 : R) ^ (k' : ℕ) * (-1 : R) ^ (q' : ℕ)) •
                  Finsupp.single (facePath q' (prismPath k' p)) 1)
              rw [hface, hk_eq, hq_eq]
              have hsign : (-1 : R) ^ (y.1 : ℕ) * (-1 : R) ^ (y.2 : ℕ) =
                  -((-1 : R) ^ (k' : ℕ) * (-1 : R) ^ (q' : ℕ)) := by
                have hkval : (k' : ℕ) = (y.2 : ℕ) + 1 := Fin.val_succ _
                have hqval : (q' : ℕ) = (y.1 : ℕ) := rfl
                rw [hkval, hqval, pow_succ]
                ring
              rw [hsign, neg_smul])
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun y hy ↦
              (y.2.castSucc, y.1.succ))
            (fun y hy ↦ by
              simp only [P3, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                Fin.val_castSucc, Fin.val_succ]
              exact Nat.succ_lt_succ (Finset.mem_filter.mp hy).2)
            (fun y₁ _ y₂ _ heq ↦ by
              have h2 : y₁.2 = y₂.2 := Fin.castSucc_injective _ (congrArg Prod.fst heq)
              have h1 : y₁.1 = y₂.1 := Fin.succ_injective _ (congrArg Prod.snd heq)
              exact Prod.ext h1 h2)
            (fun x hx ↦ by
              have hlt : x.1.1 + 1 < x.2.1 := Fin.lt_def.mp (Finset.mem_filter.mp hx).2
              have hx2_pos : 0 < x.2.1 := by omega
              let q : Fin (n + 2) := ⟨x.2.1 - 1, by have := x.2.isLt; omega⟩
              let k : Fin (n + 1) := ⟨x.1.1, by have := x.2.isLt; omega⟩
              refine ⟨(q, k), ?_, ?_⟩
              · simp only [R2, Finset.mem_filter, Finset.mem_univ, true_and, q, k]
                omega
              · ext <;> simp [q, k, Nat.sub_add_cancel hx2_pos])
            (fun y hy ↦ by
              have hlt : y.2.1 < y.1.1 := (Finset.mem_filter.mp hy).2
              let k' : Fin (n + 2) := y.2.castSucc
              let q' : Fin (n + 3) := y.1.succ
              have hqgt : k'.succ < q' := by
                rw [Fin.lt_def]; simp [k', q']; omega
              have hface := facePath_prismPath_gt q' k' p hqgt
              have hk_eq : (⟨k'.1, by
                  have h1 : k'.1 + 1 < q'.1 := by simpa [Fin.lt_def] using hqgt
                  have h2 : q'.1 < n + 3 := q'.isLt
                  omega⟩ : Fin (n + 1)) = y.2 := Fin.ext rfl
              have hq_eq : (⟨q'.1 - 1, by have := q'.isLt; omega⟩ : Fin (n + 2)) = y.1 :=
                Fin.ext (by simp [q'])
              change ((-1 : R) ^ (y.1 : ℕ) * (-1 : R) ^ (y.2 : ℕ)) •
                  Finsupp.single (prismPath y.2 (facePath y.1 p)) 1 =
                -(((-1 : R) ^ (k' : ℕ) * (-1 : R) ^ (q' : ℕ)) •
                  Finsupp.single (facePath q' (prismPath k' p)) 1)
              rw [hface, hk_eq, hq_eq]
              have hsign : (-1 : R) ^ (y.1 : ℕ) * (-1 : R) ^ (y.2 : ℕ) =
                  -((-1 : R) ^ (k' : ℕ) * (-1 : R) ^ (q' : ℕ)) := by
                have hqval : (q' : ℕ) = (y.1 : ℕ) + 1 := Fin.val_succ _
                have hkval : (k' : ℕ) = (y.2 : ℕ) := rfl
                rw [hqval, hkval, pow_succ]
                ring
              rw [hsign, neg_smul])
      rw [hP1b_eq, hP2_eq, hR]
      calc (∑ x ∈ P1a, f x.1 x.2 + ∑ k : Fin (n + 2), f k k.castSucc +
            ∑ k : Fin (n + 2), f k k.succ + ∑ x ∈ P3, f x.1 x.2) +
            -(∑ x ∈ P1a, f x.1 x.2 + ∑ x ∈ P3, f x.1 x.2)
          = ∑ k : Fin (n + 2), f k k.castSucc + ∑ k : Fin (n + 2), f k k.succ := by abel
        _ = Finsupp.single (fun i ↦ (p i, (1 : Fin 2))) (1 : R) -
              Finsupp.single (fun i ↦ (p i, (0 : Fin 2))) (1 : R) := hdiag_sum
    rw [hsingle]; abel

/-- The regular prism operator
$L_n^{\mathrm{reg}} : \mathcal{R}_n(V; R) \to \mathcal{R}_{n + 1}(V \times \mathrm{Fin}\,2; R)$
obtained by composing `allPrism` with `ofRegChain` and `toRegChain`. -/
noncomputable def regPrism (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    RegChain R V n →ₗ[R] RegChain R (V × Fin 2) (n + 1) :=
  (toRegChain R (V × Fin 2) (n + 1)).comp ((allPrism R V n).comp (ofRegChain R V n))

theorem regPrism_toRegChain (R : Type*) [CommRing R] (V : Type*) (n : ℕ) (x : AllChain R V n) :
    regPrism R V n (toRegChain R V n x) = toRegChain R (V × Fin 2) (n + 1) (allPrism R V n x) := by
  classical
  induction x using Finsupp.induction with
  | zero => simp
  | single_add p r l _ _ ih =>
    simp only [map_add, ih, add_left_inj]
    by_cases hp : IsRegularPath p
    · rw [toRegChain_single, dite_eq_left hp]
      simp [regPrism]
    · rw [toRegChain_single, dite_eq_right hp, map_zero]
      simp only [isRegularPath_iff, not_forall, not_ne_iff] at hp
      obtain ⟨j, hj⟩ := hp
      rw [allPrism_single, map_sum]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one,
        ← mul_one ((-1 : R) ^ (k : ℕ) * r), ← smul_eq_mul,
        ← Finsupp.smul_single (a := prismPath k p) (b := (1 : R)), map_smul,
        toRegChain_single, dite_eq_right, smul_zero]
      intro hreg
      rcases le_or_gt k.1 j.1 with hkj | hkj
      · have heq := hreg ⟨j.1 + 1, by omega⟩
        simp only [Fin.castSucc_mk, Fin.succ_mk] at heq
        rw [prismPath_apply_gt _ _ (by simp; omega),
          prismPath_apply_gt _ _ (by simp; omega)] at heq
        have hj1 : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = j.castSucc := Fin.ext (by simp)
        have hj2 : (⟨j.1 + 1 + 1 - 1, by omega⟩ : Fin (n + 1)) = j.succ := Fin.ext (by simp)
        rw [hj1, hj2] at heq
        exact heq (Prod.ext hj rfl)
      · have heq := hreg ⟨j.1, by omega⟩
        simp only [Fin.castSucc_mk, Fin.succ_mk] at heq
        rw [prismPath_apply_le _ _ (by simp; omega),
          prismPath_apply_le _ _ (by simp; omega)] at heq
        exact heq (Prod.ext hj rfl)

/-- Regular prism homotopy boundary identity at degree `0`:
$\partial_0^{\mathrm{reg}} L_0^{\mathrm{reg}}(x) = j_{\bullet}(x) - i_{\bullet}(x)$. -/
theorem regBoundary_regPrism_zero (R : Type*) [CommRing R] (V : Type*) (x : RegChain R V 0) :
    regBoundary R (V × Fin 2) 0 (regPrism R V 0 x) =
      regChainMap R (fun v ↦ (v, (1 : Fin 2))) 0 x -
        regChainMap R (fun v ↦ (v, (0 : Fin 2))) 0 x := by
  have hx : x = toRegChain R V 0 (ofRegChain R V 0 x) := by
    rw [← LinearMap.comp_apply, toRegChain_comp_ofRegChain, LinearMap.id_apply]
  rw [hx, regPrism_toRegChain, regBoundary_toRegChain, allBoundary_allPrism_zero,
    map_sub, regChainMap_toRegChain, regChainMap_toRegChain]

/-- Regular prism homotopy boundary identity at degree `n + 1`:
$\partial_{n + 1}^{\mathrm{reg}} L_{n + 1}^{\mathrm{reg}}(x) +
L_n^{\mathrm{reg}}(\partial_n^{\mathrm{reg}} x) = j_{\bullet}(x) - i_{\bullet}(x)$. -/
theorem regBoundary_regPrism_succ (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (x : RegChain R V (n + 1)) :
    regBoundary R (V × Fin 2) (n + 1) (regPrism R V (n + 1) x) +
        regPrism R V n (regBoundary R V n x) =
      regChainMap R (fun v ↦ (v, (1 : Fin 2))) (n + 1) x -
        regChainMap R (fun v ↦ (v, (0 : Fin 2))) (n + 1) x := by
  have hx : x = toRegChain R V (n + 1) (ofRegChain R V (n + 1) x) := by
    rw [← LinearMap.comp_apply, toRegChain_comp_ofRegChain, LinearMap.id_apply]
  rw [hx, regPrism_toRegChain, regBoundary_toRegChain, regBoundary_toRegChain,
    regPrism_toRegChain, ← map_add, allBoundary_allPrism_succ, map_sub,
    regChainMap_toRegChain, regChainMap_toRegChain]

theorem regPrism_mem_allowedRegSubmodule (R : Type*) [CommRing R] {V : Type*}
    (P : PathComplex V) (n : ℕ) {x : RegChain R V n} (hx : x ∈ allowedRegSubmodule R P n) :
    regPrism R V n x ∈ allowedRegSubmodule R P.cylinder (n + 1) := by
  classical
  rw [mem_allowedRegSubmodule_iff] at hx ⊢
  intro q hq
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum] at hq
  obtain ⟨p, hp, hqp⟩ := Finsupp.mem_support_finsetSum q hq
  simp only [regPrism, LinearMap.comp_apply, ofRegChain_single, allPrism_single, map_sum,
    map_smul] at hqp
  obtain ⟨k, _, hqk⟩ := Finsupp.mem_support_finsetSum q hqp
  rw [toRegChain_single] at hqk
  split_ifs at hqk with hreg
  · have hsub : q ∈
        (Finsupp.single (⟨prismPath k p.1, hreg⟩ : RegPath (V × Fin 2) (n + 1))
          ((-1 : R) ^ (k : ℕ) * x p)).support := by
      simpa [Finsupp.smul_single, smul_eq_mul, mul_one] using hqk
    have hsub' := Finsupp.support_single_subset hsub
    rw [Finset.mem_singleton] at hsub'
    subst hsub'
    exact P.prismPath_mem_cylinder k (hx p hp)
  · simp at hqk

theorem regPrism_mem_omegaSubmodule (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    (n : ℕ) {x : RegChain R V n} (hx : x ∈ omegaSubmodule R P n) :
    regPrism R V n x ∈ omegaSubmodule R P.cylinder (n + 1) := by
  cases n with
  | zero =>
    refine ⟨regPrism_mem_allowedRegSubmodule R P 0 hx, ?_⟩
    change regBoundary R (V × Fin 2) 0 (regPrism R V 0 x) ∈ allowedRegSubmodule R P.cylinder 0
    rw [regBoundary_regPrism_zero]
    exact sub_mem
      (regChainMap_mem_allowedRegSubmodule R P.inrCylinder 0 hx)
      (regChainMap_mem_allowedRegSubmodule R P.inlCylinder 0 hx)
  | succ m =>
    refine ⟨regPrism_mem_allowedRegSubmodule R P (m + 1) hx.1, ?_⟩
    change regBoundary R (V × Fin 2) (m + 1) (regPrism R V (m + 1) x) ∈
      allowedRegSubmodule R P.cylinder (m + 1)
    have hcomm := regBoundary_regPrism_succ R V m x
    have hbd : regBoundary R (V × Fin 2) (m + 1) (regPrism R V (m + 1) x) =
        (regChainMap R P.inrCylinder.mapVerts (m + 1) x -
          regChainMap R P.inlCylinder.mapVerts (m + 1) x) -
          regPrism R V m (regBoundary R V m x) := by
      change regBoundary R (V × Fin 2) (m + 1) (regPrism R V (m + 1) x) =
        (regChainMap R (fun v ↦ (v, (1 : Fin 2))) (m + 1) x -
          regChainMap R (fun v ↦ (v, (0 : Fin 2))) (m + 1) x) -
          regPrism R V m (regBoundary R V m x)
      rw [← hcomm]; abel
    rw [hbd]
    exact sub_mem
      (sub_mem
        (regChainMap_mem_allowedRegSubmodule R P.inrCylinder (m + 1) hx.1)
        (regChainMap_mem_allowedRegSubmodule R P.inlCylinder (m + 1) hx.1))
      (regPrism_mem_allowedRegSubmodule R P m hx.2)

/-- The restricted prism operator $\Omega_n(P; R) \to \Omega_{n + 1}(P^{\uparrow}; R)$. -/
noncomputable def omegaPrism (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) (n : ℕ) :
    omegaSubmodule R P n →ₗ[R] omegaSubmodule R P.cylinder (n + 1) where
  toFun x := ⟨regPrism R V n x.1, regPrism_mem_omegaSubmodule R P n x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

@[simp] theorem coe_omegaPrism (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) (n : ℕ)
    (x : omegaSubmodule R P n) :
    (omegaPrism R P n x : RegChain R (V × Fin 2) (n + 1)) = regPrism R V n x.1 := rfl

/-- The bottom and top cylinder inclusions $i_{\bullet}, j_{\bullet} : P \to P^{\uparrow}$ induce
identical maps on regular path homology. -/
theorem pathHomologyMap_inlCylinder_eq_inrCylinder (R : Type*) [CommRing R] {V : Type*}
    (P : PathComplex V) (n : ℕ) :
    pathHomologyMap R P.inlCylinder n = pathHomologyMap R P.inrCylinder n := by
  refine LinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H z =>
    simp only [pathHomologyMap_mk]
    symm
    rw [Submodule.Quotient.eq]
    refine ⟨omegaPrism R P n z.1, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    cases n with
    | zero =>
      change regBoundary R (V × Fin 2) 0 (regPrism R V 0 z.1.1) =
        regChainMap R P.inrCylinder.mapVerts 0 z.1.1 -
          regChainMap R P.inlCylinder.mapVerts 0 z.1.1
      exact regBoundary_regPrism_zero R V z.1.1
    | succ m =>
      have hz := LinearMap.mem_ker.mp z.2
      have h0 : regBoundary R V m z.1.1 = 0 := congrArg Subtype.val hz
      change regBoundary R (V × Fin 2) (m + 1) (regPrism R V (m + 1) z.1.1) =
        regChainMap R P.inrCylinder.mapVerts (m + 1) z.1.1 -
          regChainMap R P.inlCylinder.mapVerts (m + 1) z.1.1
      have hcomm := regBoundary_regPrism_succ R V m z.1.1
      rw [h0, map_zero, add_zero] at hcomm
      exact hcomm

/-- One-step cylinder homotopy invariance of regular path homology. -/
theorem pathHomologyMap_eq_of_cylinderHom (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} {f₀ f₁ : P₁.Hom P₂}
    (h : PathComplex.CylinderHomotopic f₀ f₁) (n : ℕ) :
    pathHomologyMap R f₀ n = pathHomologyMap R f₁ n := by
  rcases h with ⟨F, rfl, rfl⟩
  rw [pathHomologyMap_comp, pathHomologyMap_comp,
    pathHomologyMap_inlCylinder_eq_inrCylinder R P₁ n]

/-- Homotopic path-complex morphisms induce identical maps on regular path homology. -/
theorem pathHomologyMap_eq_of_homotopic (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} {f g : P₁.Hom P₂}
    (h : PathComplex.Homotopic f g) (n : ℕ) :
    pathHomologyMap R f n = pathHomologyMap R g n := by
  induction h with
  | rel _ _ hcyl => exact pathHomologyMap_eq_of_cylinderHom R hcyl n
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Homotopy-equivalent path complexes have isomorphic regular path homology. -/
noncomputable def pathHomologyIso_of_homotopyEquiv (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (h : P₁.HomotopyEquiv P₂) (n : ℕ) :
    pathHomology R P₁ n ≃ₗ[R] pathHomology R P₂ n := by
  classical
  let f := h.choose
  let g := h.choose_spec.choose
  have hfg := pathHomologyMap_eq_of_homotopic R h.choose_spec.choose_spec.1 n
  have hgf := pathHomologyMap_eq_of_homotopic R h.choose_spec.choose_spec.2 n
  rw [pathHomologyMap_comp, pathHomologyMap_id] at hfg hgf
  exact LinearEquiv.ofLinearMap (pathHomologyMap R f n) (pathHomologyMap R g n) hfg hgf

/-- Contractibility of the complete path complex $\Pi_V$: for any nonempty `V`,
`fullPathComplex V` is homotopy equivalent to the one-vertex path complex `fullPathComplex Unit`.
-/
theorem fullPathComplex_homotopyEquiv_unit (V : Type*) [Nonempty V] :
    (fullPathComplex V).HomotopyEquiv (fullPathComplex Unit) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let f : (fullPathComplex V).Hom (fullPathComplex Unit) :=
    ⟨fun _ ↦ (), fun _ ↦ Set.mem_univ _⟩
  let g : (fullPathComplex Unit).Hom (fullPathComplex V) :=
    ⟨fun _ ↦ v₀, fun _ ↦ Set.mem_univ _⟩
  refine ⟨f, g, ?_, ?_⟩
  · have hfg : f.comp g = PathComplex.Hom.id (fullPathComplex Unit) := by
      ext u
    rw [hfg]
    exact PathComplex.Homotopic.refl _
  · refine PathComplex.CylinderHomotopic.homotopic ?_
    refine ⟨⟨fun p ↦ if p.2 = 0 then v₀ else p.1, fun _ ↦ Set.mem_univ _⟩, ?_, ?_⟩
    · ext v; rfl
    · ext v; rfl

/-- Regular path homology of the one-vertex complex in degree `0` is isomorphic to `R`. -/
noncomputable def pathHomology_fullPathComplex_unit_zero (R : Type*) [CommRing R] :
    pathHomology R (fullPathComplex Unit) 0 ≃ₗ[R] R := by
  let p₀ : RegPath Unit 0 := ⟨fun _ ↦ (), isRegularPath_zero _⟩
  have hbot : boundariesSubmodule R (fullPathComplex Unit) 0 = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨x, rfl⟩
    have hx_zero : x.1 = 0 := by
      ext q
      exact absurd q.2 (not_isRegularPath_succ_of_subsingleton q.1)
    apply Subtype.ext
    apply Subtype.ext
    change regBoundary R Unit 0 x.1 = 0
    rw [hx_zero, map_zero]
  have eQuot : pathHomology R (fullPathComplex Unit) 0 ≃ₗ[R]
      cyclesSubmodule R (fullPathComplex Unit) 0 :=
    (Submodule.quotEquivOfEqBot _ hbot)
  have eTop : cyclesSubmodule R (fullPathComplex Unit) 0 ≃ₗ[R]
      omegaSubmodule R (fullPathComplex Unit) 0 :=
    Submodule.topEquiv
  have eOmega : omegaSubmodule R (fullPathComplex Unit) 0 ≃ₗ[R] RegChain R Unit 0 :=
    LinearEquiv.ofLinearMap
      (Submodule.subtype _)
      (LinearMap.codRestrict _ LinearMap.id fun x ↦ by
        rw [omegaSubmodule_zero, mem_allowedRegSubmodule_iff]
        intro _ _; exact Set.mem_univ _)
      (by ext x; rfl) (by ext x; rfl)
  have eSing : RegChain R Unit 0 ≃ₗ[R] R :=
    { toFun := fun x ↦ x p₀
      map_add' := fun x y ↦ rfl
      map_smul' := fun r x ↦ rfl
      invFun := fun r ↦ Finsupp.single p₀ r
      left_inv := fun x ↦ by
        ext q
        have hqp : q = p₀ := by ext i
        subst hqp
        simp
      right_inv := fun r ↦ by simp }
  exact eQuot.trans (eTop.trans (eOmega.trans eSing))

/-- For any nonempty `V`, $H_0(\Pi_V; R) \simeq_R R$. -/
noncomputable def pathHomology_fullPathComplex_zero (R : Type*) [CommRing R] (V : Type*)
    [Nonempty V] :
    pathHomology R (fullPathComplex V) 0 ≃ₗ[R] R :=
  (pathHomologyIso_of_homotopyEquiv R (fullPathComplex_homotopyEquiv_unit V) 0).trans
    (pathHomology_fullPathComplex_unit_zero R)

/-- For any `V` (including empty) and `n : ℕ`, $H_{n + 1}(\Pi_V; R)$ vanishes. -/
theorem subsingleton_pathHomology_fullPathComplex_succ (R : Type*) [CommRing R] (V : Type*)
    (n : ℕ) :
    Subsingleton (pathHomology R (fullPathComplex V) (n + 1)) := by
  by_cases hV : Nonempty V
  · have e := pathHomologyIso_of_homotopyEquiv R (fullPathComplex_homotopyEquiv_unit V) (n + 1)
    have hsubUnit : Subsingleton (pathHomology R (fullPathComplex Unit) (n + 1)) := by
      refine subsingleton_pathHomology_of_allowed_eq_bot ?_
      rw [eq_bot_iff]
      intro x _
      ext q
      exact absurd q.2 (not_isRegularPath_succ_of_subsingleton q.1)
    exact e.toEquiv.subsingleton
  · refine subsingleton_pathHomology_of_allowed_eq_bot ?_
    rw [eq_bot_iff]
    intro x _
    ext q
    exact False.elim (hV ⟨q.1 0⟩)

end PrismHomotopy

/-! ## 2. Category $\mathcal{D}$ of Loopless Digraphs, $\mathfrak{D}$, Box Product, and Homotopy -/

section Digraphs

/-- Morphism of digraphs `G₁ → G₂`: a vertex map sending every directed edge `(u, v)` of `G₁`
either to a directed edge `(f u, f v)` of `G₂` or collapsing `f u = f v`. -/
@[ext]
structure DigraphMap {V W : Type*} (G₁ : Digraph V) (G₂ : Digraph W) where
  /-- The underlying vertex map. -/
  mapVerts : V → W
  /-- Directed edges are mapped to directed edges or collapsed. -/
  map_adj : ∀ {u v : V}, G₁.Adj u v → G₂.Adj (mapVerts u) (mapVerts v) ∨ mapVerts u = mapVerts v

/-- Identity digraph map. -/
def DigraphMap.id {V : Type*} (G : Digraph V) : DigraphMap G G where
  mapVerts := _root_.id
  map_adj h := Or.inl h

@[simp] theorem DigraphMap.id_mapVerts {V : Type*} (G : Digraph V) :
    (DigraphMap.id G).mapVerts = _root_.id := rfl

/-- Composition of digraph maps. -/
def DigraphMap.comp {U V W : Type*}
    {G₁ : Digraph U} {G₂ : Digraph V} {G₃ : Digraph W}
    (g : DigraphMap G₂ G₃) (f : DigraphMap G₁ G₂) : DigraphMap G₁ G₃ where
  mapVerts := g.mapVerts ∘ f.mapVerts
  map_adj h := by
    rcases f.map_adj h with h' | heq
    · exact g.map_adj h'
    · exact Or.inr (congrArg g.mapVerts heq)

@[simp] theorem DigraphMap.comp_mapVerts {U V W : Type*}
    {G₁ : Digraph U} {G₂ : Digraph V} {G₃ : Digraph W}
    (g : DigraphMap G₂ G₃) (f : DigraphMap G₁ G₂) :
    (g.comp f).mapVerts = g.mapVerts ∘ f.mapVerts := rfl

/-- Bundled object of the category $\mathcal{D}$ of loopless digraphs. -/
structure LooplessDigraphCat where
  /-- The underlying vertex type. -/
  V : Type u
  /-- The digraph structure on `V`. -/
  digraph : Digraph V
  /-- Looplessness condition `∀ v, ¬ digraph.Adj v v`. -/
  isLoopless : digraph.IsLoopless

/-- Category instance on `LooplessDigraphCat` ($\mathcal{D}$). -/
instance instCategoryLooplessDigraphCat : Category LooplessDigraphCat.{u} where
  Hom G₁ G₂ := DigraphMap G₁.digraph G₂.digraph
  id G := DigraphMap.id G.digraph
  comp f g := DigraphMap.comp g f
  id_comp _ := DigraphMap.ext rfl
  comp_id _ := DigraphMap.ext rfl
  assoc _ _ _ := DigraphMap.ext rfl

@[simp] theorem LooplessDigraphCat.id_mapVerts (G : LooplessDigraphCat.{u}) :
    DigraphMap.mapVerts (𝟙 G) = _root_.id := rfl

@[simp] theorem LooplessDigraphCat.comp_mapVerts {G₁ G₂ G₃ : LooplessDigraphCat.{u}}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) :
    DigraphMap.mapVerts (f ≫ g) = DigraphMap.mapVerts g ∘ DigraphMap.mapVerts f := rfl

/-- Allowed elementary `n`-paths in a digraph `G`: every consecutive pair `(p k, p (k + 1))`
is either a directed edge of `G` or equal. -/
def isDigraphAllowedPath {V : Type*} (G : Digraph V) {n : ℕ}
    (p : Fin (n + 1) → V) : Prop :=
  ∀ k : Fin n, G.Adj (p k.castSucc) (p k.succ) ∨ p k.castSucc = p k.succ

@[simp, grind =] theorem isDigraphAllowedPath_iff {V : Type*} (G : Digraph V) {n : ℕ}
    (p : Fin (n + 1) → V) :
    isDigraphAllowedPath G p ↔
      ∀ k : Fin n, G.Adj (p k.castSucc) (p k.succ) ∨ p k.castSucc = p k.succ :=
  .rfl

/-- `isDigraphAllowedPath` is closed under `dropFirst`. -/
theorem isDigraphAllowedPath_dropFirst {V : Type*} (G : Digraph V) {n : ℕ}
    {p : Fin (n + 2) → V} (hp : isDigraphAllowedPath G p) :
    isDigraphAllowedPath G (dropFirst p) :=
  fun k ↦ hp k.succ

/-- `isDigraphAllowedPath` is closed under `dropLast`. -/
theorem isDigraphAllowedPath_dropLast {V : Type*} (G : Digraph V) {n : ℕ}
    {p : Fin (n + 2) → V} (hp : isDigraphAllowedPath G p) :
    isDigraphAllowedPath G (dropLast p) := by
  intro k
  simpa [dropLast_apply] using hp k.castSucc

/-- The GLMY path complex $\mathfrak{D}(G)$ associated to a digraph `G`. -/
def digraphPathComplex {V : Type*} (G : Digraph V) : PathComplex V where
  paths _ := { p | isDigraphAllowedPath G p }
  dropFirst_mem := isDigraphAllowedPath_dropFirst G
  dropLast_mem := isDigraphAllowedPath_dropLast G

@[simp] theorem mem_digraphPathComplex_iff {V : Type*} (G : Digraph V) {n : ℕ}
    {p : Fin (n + 1) → V} :
    p ∈ (digraphPathComplex G).paths n ↔
      ∀ k : Fin n, G.Adj (p k.castSucc) (p k.succ) ∨ p k.castSucc = p k.succ := .rfl

/-- Path-complex morphism $\mathfrak{D}(f)$ induced by a digraph map `f : DigraphMap G₁ G₂`. -/
def digraphMapToPathComplexHom {V W : Type*} {G₁ : Digraph V} {G₂ : Digraph W}
    (f : DigraphMap G₁ G₂) : (digraphPathComplex G₁).Hom (digraphPathComplex G₂) where
  mapVerts := f.mapVerts
  map_paths hp k := by
    rcases hp k with hadj | heq
    · exact f.map_adj hadj
    · exact Or.inr (congrArg f.mapVerts heq)

@[simp] theorem digraphMapToPathComplexHom_mapVerts {V W : Type*}
    {G₁ : Digraph V} {G₂ : Digraph W} (f : DigraphMap G₁ G₂) :
    (digraphMapToPathComplexHom f).mapVerts = f.mapVerts := rfl

@[simp] theorem digraphMapToPathComplexHom_id {V : Type*} (G : Digraph V) :
    digraphMapToPathComplexHom (DigraphMap.id G) = PathComplex.Hom.id (digraphPathComplex G) :=
  rfl

theorem digraphMapToPathComplexHom_comp {U V W : Type*}
    {G₁ : Digraph U} {G₂ : Digraph V} {G₃ : Digraph W}
    (g : DigraphMap G₂ G₃) (f : DigraphMap G₁ G₂) :
    digraphMapToPathComplexHom (g.comp f) =
      (digraphMapToPathComplexHom g).comp (digraphMapToPathComplexHom f) :=
  rfl

/-- Functor $\mathfrak{D} : \mathcal{D} \to \mathcal{P}$ sending loopless digraphs to their
GLMY path complexes. -/
def digraphPathComplexFunctor : LooplessDigraphCat.{u} ⥤ PathComplexCat.{u} where
  obj G := ⟨G.V, digraphPathComplex G.digraph⟩
  map f := digraphMapToPathComplexHom f
  map_id _ := PathComplex.Hom.ext rfl
  map_comp _ _ := PathComplex.Hom.ext rfl

/-- Regular path homology of a digraph `G`. -/
abbrev digraphPathHomology (R : Type*) [CommRing R] {V : Type*} (G : Digraph V)
    (n : ℕ) : Type _ :=
  pathHomology R (digraphPathComplex G) n

/-- Bottom inclusion $i_{\bullet} : G \to G \mathbin{\square} I_1$. -/
def digraphInlBoxInterval {V : Type*} (G : Digraph V) :
    DigraphMap G (G.boxProd (Digraph.orientedPath 2)) where
  mapVerts v := (v, 0)
  map_adj h := Or.inl (Or.inl ⟨h, rfl⟩)

/-- Top inclusion $j_{\bullet} : G \to G \mathbin{\square} I_1$. -/
def digraphInrBoxInterval {V : Type*} (G : Digraph V) :
    DigraphMap G (G.boxProd (Digraph.orientedPath 2)) where
  mapVerts v := (v, 1)
  map_adj h := Or.inl (Or.inl ⟨h, rfl⟩)

/-- Canonical inclusion $\mathfrak{D}(G)^{\uparrow} \to \mathfrak{D}(G \mathbin{\square} I_1)$
on the vertex set `V × Fin 2`. -/
def cylinderToBoxInterval {V : Type*} (G : Digraph V) :
    (digraphPathComplex G).cylinder.Hom
      (digraphPathComplex (G.boxProd (Digraph.orientedPath 2))) where
  mapVerts := _root_.id
  map_paths {n} {q} hq := by
    cases n with
    | zero =>
      intro k; exact Fin.elim0 k
    | succ m =>
      rw [PathComplex.mem_cylinder_paths_succ] at hq
      rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k, p, hp, rfl⟩
      · intro r
        rcases hp r with hadj | heq
        · exact Or.inl (Or.inl ⟨hadj, rfl⟩)
        · exact Or.inr (Prod.ext heq rfl)
      · intro r
        rcases hp r with hadj | heq
        · exact Or.inl (Or.inl ⟨hadj, rfl⟩)
        · exact Or.inr (Prod.ext heq rfl)
      · intro r
        dsimp only [Function.id_comp, Function.comp_id]
        by_cases hr_lt : r.1 < k.1
        · have hr1 : r.castSucc.1 ≤ k.1 := by simp [hr_lt.le]
          have hr2 : r.succ.1 ≤ k.1 := by simp [Nat.succ_le_of_lt hr_lt]
          rw [prismPath_apply_le _ _ hr1, prismPath_apply_le _ _ hr2]
          rcases hp ⟨r.1, by have := k.isLt; omega⟩ with hadj | heq
          · exact Or.inl (Or.inl ⟨hadj, rfl⟩)
          · exact Or.inr (Prod.ext heq rfl)
        · by_cases hr_eq : r.1 = k.1
          · have hr1 : r.castSucc.1 ≤ k.1 := by simp [hr_eq]
            have hr2 : k.1 < r.succ.1 := by simp [hr_eq]
            rw [prismPath_apply_le _ _ hr1, prismPath_apply_gt _ _ hr2]
            refine Or.inl (Or.inr ⟨?_, rfl⟩)
            have hk_eq : (⟨r.castSucc.1, by have := r.isLt; omega⟩ : Fin (m + 1)) =
                ⟨r.succ.1 - 1, by have := r.isLt; omega⟩ := by
              ext; simp
            rw [hk_eq]
          · have hr_gt : k.1 < r.1 := by omega
            have hr1 : k.1 < r.castSucc.1 := by simp [hr_gt]
            have hr2 : k.1 < r.succ.1 := by simp; omega
            rw [prismPath_apply_gt _ _ hr1, prismPath_apply_gt _ _ hr2]
            have hr_pos : 0 < r.1 := by omega
            let r' : Fin m := ⟨r.1 - 1, by have := r.isLt; omega⟩
            rcases hp r' with hadj | heq
            · refine Or.inl (Or.inl ⟨?_, rfl⟩)
              have h1 : (⟨r.castSucc.1 - 1, by have := r.isLt; omega⟩ : Fin (m + 1)) =
                  r'.castSucc := by ext; simp [r']
              have h2 : (⟨r.succ.1 - 1, by have := r.isLt; omega⟩ : Fin (m + 1)) =
                  r'.succ := by ext; simp [r']; omega
              rw [h1, h2]
              exact hadj
            · refine Or.inr (Prod.ext ?_ rfl)
              have h1 : (⟨r.castSucc.1 - 1, by have := r.isLt; omega⟩ : Fin (m + 1)) =
                  r'.castSucc := by ext; simp [r']
              have h2 : (⟨r.succ.1 - 1, by have := r.isLt; omega⟩ : Fin (m + 1)) =
                  r'.succ := by ext; simp [r']; omega
              rw [h1, h2]
              exact heq

/-- One-step digraph homotopy between `f₀, f₁ : DigraphMap G₁ G₂`. -/
def DigraphOneStepHomotopic {V W : Type*} {G₁ : Digraph V} {G₂ : Digraph W}
    (f₀ f₁ : DigraphMap G₁ G₂) : Prop :=
  ∃ F : DigraphMap (G₁.boxProd (Digraph.orientedPath 2)) G₂,
    F.comp (digraphInlBoxInterval G₁) = f₀ ∧ F.comp (digraphInrBoxInterval G₁) = f₁

/-- Equivalence relation of digraph homotopy generated by one-step digraph homotopies. -/
def DigraphHomotopic {V W : Type*} {G₁ : Digraph V} {G₂ : Digraph W}
    (f g : DigraphMap G₁ G₂) : Prop :=
  Relation.EqvGen DigraphOneStepHomotopic f g

/-- Homotopy equivalence of digraphs. -/
def DigraphHomotopyEquiv {V W : Type*} (G₁ : Digraph V) (G₂ : Digraph W) :
    Prop :=
  ∃ (f : DigraphMap G₁ G₂) (g : DigraphMap G₂ G₁),
    DigraphHomotopic (f.comp g) (DigraphMap.id G₂) ∧
    DigraphHomotopic (g.comp f) (DigraphMap.id G₁)

/-- A one-step digraph homotopy induces a cylinder homotopy of path-complex morphisms. -/
theorem digraphMapToPathComplexHom_cylinderHomotopic {V W : Type*}
    {G₁ : Digraph V} {G₂ : Digraph W} {f₀ f₁ : DigraphMap G₁ G₂}
    (h : DigraphOneStepHomotopic f₀ f₁) :
    PathComplex.CylinderHomotopic
      (digraphMapToPathComplexHom f₀) (digraphMapToPathComplexHom f₁) := by
  rcases h with ⟨F, rfl, rfl⟩
  refine ⟨(digraphMapToPathComplexHom F).comp (cylinderToBoxInterval G₁), ?_, ?_⟩
  · ext v; rfl
  · ext v; rfl

/-- Homotopic digraph maps induce homotopic path-complex morphisms. -/
theorem digraphMapToPathComplexHom_homotopic {V W : Type*}
    {G₁ : Digraph V} {G₂ : Digraph W} {f g : DigraphMap G₁ G₂}
    (h : DigraphHomotopic f g) :
    PathComplex.Homotopic
      (digraphMapToPathComplexHom f) (digraphMapToPathComplexHom g) := by
  induction h with
  | rel _ _ hstep => exact (digraphMapToPathComplexHom_cylinderHomotopic hstep).homotopic
  | refl _ => exact PathComplex.Homotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Homotopic digraph maps induce identical maps on digraph regular path homology. -/
theorem digraphPathHomologyMap_eq_of_homotopic (R : Type*) [CommRing R] {V W : Type*}
    {G₁ : Digraph V} {G₂ : Digraph W} {f g : DigraphMap G₁ G₂}
    (h : DigraphHomotopic f g) (n : ℕ) :
    pathHomologyMap R (digraphMapToPathComplexHom f) n =
      pathHomologyMap R (digraphMapToPathComplexHom g) n :=
  pathHomologyMap_eq_of_homotopic R (digraphMapToPathComplexHom_homotopic h) n

/-- Homotopy-equivalent digraphs have isomorphic regular path homology. -/
noncomputable def digraphPathHomologyIso_of_homotopyEquiv (R : Type*) [CommRing R]
    {V W : Type*} {G₁ : Digraph V} {G₂ : Digraph W}
    (h : DigraphHomotopyEquiv G₁ G₂) (n : ℕ) :
    digraphPathHomology R G₁ n ≃ₗ[R] digraphPathHomology R G₂ n := by
  classical
  let f := h.choose
  let g := h.choose_spec.choose
  have hfg := digraphPathHomologyMap_eq_of_homotopic R h.choose_spec.choose_spec.1 n
  have hgf := digraphPathHomologyMap_eq_of_homotopic R h.choose_spec.choose_spec.2 n
  have h1 : (pathHomologyMap R (digraphMapToPathComplexHom g) n).comp
      (pathHomologyMap R (digraphMapToPathComplexHom f) n) = LinearMap.id := by
    rw [← pathHomologyMap_comp, ← digraphMapToPathComplexHom_comp, hgf,
      digraphMapToPathComplexHom_id, pathHomologyMap_id]
  have h2 : (pathHomologyMap R (digraphMapToPathComplexHom f) n).comp
      (pathHomologyMap R (digraphMapToPathComplexHom g) n) = LinearMap.id := by
    rw [← pathHomologyMap_comp, ← digraphMapToPathComplexHom_comp, hfg,
      digraphMapToPathComplexHom_id, pathHomologyMap_id]
  exact LinearEquiv.ofLinearMap
    (pathHomologyMap R (digraphMapToPathComplexHom f) n)
    (pathHomologyMap R (digraphMapToPathComplexHom g) n) h2 h1

end Digraphs

end Papers.arxiv_2109_09842
