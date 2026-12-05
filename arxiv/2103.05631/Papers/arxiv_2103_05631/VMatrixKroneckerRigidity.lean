module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05631.VMatrixDecomp

/-!
# Rigidity Reduction and General Score Bound for V-Matrix Kronecker Products

This module formalizes Lemmas 3.4, 3.5, and 3.6 of Bohdan Kivva, *"Improved upper bounds for the
rigidity of Kronecker products"* (`arXiv:2103.05631`), under standard Lean axioms.

## Main definitions

* `rowCandidates`, `colCandidates`, `maxRowCandidates`, `maxColCandidates`: row and column
  candidate support sets and their maximal cardinalities for a weighted score threshold $\delta$.

## Main results

* `rowColumnRigidity_uniformKronecker_le_vMatrix`: **Lemma 3.4** (`\label{lem:rigid-reduct-Gd}`),
  reducing the row–column rigidity of uniform-size Kronecker products to V-matrix Kronecker
  products.
* `rowColumnRigidity_piKronecker_le_vMatrix`: **Lemma 3.5** (`\label{lem:rigid-reduct-Gd-gen}`),
  reducing the row–column rigidity of unequal-size Kronecker products to V-matrix Kronecker
  products.
* `rowColumnRigidity_vMatrixKronecker_le`: **Lemma 3.6** (`\label{lem:rig-general}`), the general
  score-partition upper bound on the row–column rigidity of V-matrix Kronecker products.
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### 1. Rigidity reduction to V-matrix Kronecker products (Lemmas 3.4 and 3.5) -/

section RigidityReduction

private lemma rowColumnRigidity_list_prod_le {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    (l : List (Matrix n n F)) (r B : ℕ) (hl : ∀ A ∈ l, rowColumnRigidity A r ≤ B) :
    rowColumnRigidity l.prod (l.length * r) ≤ B ^ l.length := by
  induction l with
  | nil =>
    simp only [List.prod_nil, List.length_nil, zero_mul, pow_zero]
    exact rowColumnRigidity_zero_le_one_of_isMonomialMatrix isMonomialMatrix_one
  | cons A t ih =>
    simp only [List.prod_cons, List.length_cons]
    have hlen : (t.length + 1) * r = r + t.length * r := by ring
    rw [hlen, pow_succ']
    have hA : rowColumnRigidity A r ≤ B := hl A (List.mem_cons_self ..)
    have ht : rowColumnRigidity t.prod (t.length * r) ≤ B ^ t.length :=
      ih fun M hM ↦ hl M (List.mem_cons_of_mem _ hM)
    exact (rowColumnRigidity_mul_le A t.prod r (t.length * r)).trans
      (Nat.mul_le_mul hA ht)

private lemma list_prod_ofFn_pad_left {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    {m L : ℕ} (hmL : m ≤ L) (f : Fin m → Matrix n n F) :
    (List.ofFn fun j : Fin L ↦ if hj : j.val < m then f ⟨j.val, hj⟩ else 1).prod =
      (List.ofFn f).prod := by
  have hsplit : (List.ofFn fun j : Fin L ↦ if hj : j.val < m then f ⟨j.val, hj⟩ else 1) =
      List.ofFn f ++ List.replicate (L - m) (1 : Matrix n n F) := by
    refine List.ext_getElem ?_ fun idx h1 h2 ↦ ?_
    · simp only [List.length_ofFn, List.length_append, List.length_replicate]
      omega
    · simp only [List.length_ofFn] at h1
      by_cases hlt : idx < m
      · rw [List.getElem_append_left (by simpa using hlt)]
        simp [hlt]
      · rw [List.getElem_append_right (by simpa using Nat.not_lt.mp hlt)]
        simp [hlt]
  rw [hsplit, List.prod_append, List.prod_replicate, one_pow, mul_one]

private lemma list_prod_ofFn_pad_right {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    {m L : ℕ} (hmL : m ≤ L) (f : Fin m → Matrix n n F) :
    let f' : Fin L → Matrix n n F := fun j ↦ if hj : j.val < m then f ⟨j.val, hj⟩ else 1
    (List.ofFn fun j : Fin L ↦ f' ⟨L - 1 - j.val, by omega⟩).prod =
      (List.ofFn fun j : Fin m ↦ f ⟨m - 1 - j.val, by omega⟩).prod := by
  intro f'
  have hsplit : (List.ofFn fun j : Fin L ↦ f' ⟨L - 1 - j.val, by omega⟩) =
      List.replicate (L - m) (1 : Matrix n n F) ++
        List.ofFn fun j : Fin m ↦ f ⟨m - 1 - j.val, by omega⟩ := by
    refine List.ext_getElem ?_ fun idx h1 h2 ↦ ?_
    · simp only [List.length_ofFn, List.length_append, List.length_replicate]
      omega
    · simp only [List.length_ofFn] at h1
      by_cases hlt : idx < L - m
      · rw [List.getElem_append_left (by simpa using hlt)]
        have hnot : ¬ (L - 1 - idx < m) := by omega
        simp [f', hnot]
      · rw [List.getElem_append_right (by simpa using Nat.not_lt.mp hlt)]
        have hlt' : L - 1 - idx < m := by omega
        simp only [List.getElem_ofFn, f', hlt', ↓reduceDIte]
        congr 1
        ext
        simp only [List.length_replicate]
        omega
  rw [hsplit, List.prod_append, List.prod_replicate, one_pow, one_mul]

private lemma piKronecker_list_prod {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommSemiring R]
    (L : ℕ) (Fmat : ∀ i : Fin k, Fin L → Matrix (Fin (d i)) (Fin (d i)) R) :
    piKronecker (fun i : Fin k ↦ (List.ofFn fun j : Fin L ↦ Fmat i j).prod) =
      (List.ofFn fun j : Fin L ↦ piKronecker fun i : Fin k ↦ Fmat i j).prod := by
  induction L with
  | zero =>
    simp [piKronecker_one]
  | succ L ih =>
    simp_rw [List.ofFn_succ]
    simp only [List.prod_cons, ← ih, ← piKronecker_mul]

/-- **Lemmas 3.4 and 3.5 (`\label{lem:rigid-reduct-Gd}`, `\label{lem:rigid-reduct-Gd-gen}`)**:
For matrices $M_i \in \mathbb{F}^{d_i \times d_i}$ ($i \in [k]$) with $2 \le d_i \le d_{\max}$,
$$R_{\mathbb{F}}^{rc}\left(\bigotimes_{i=0}^{k-1} M_i, (2d_{\max} - 2)r\right) \le
\left(\max_{X} R_{\mathbb{F}}^{rc}(G_{\vec{d}}(X), r)\right)^{2d_{\max} - 2}.$$ -/
theorem rowColumnRigidity_piKronecker_le_vMatrix {F : Type*} [Field F] {k : ℕ}
    {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i) {dmax : ℕ} (hdmax : 2 ≤ dmax) (hdi : ∀ i, d i ≤ dmax)
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F) (r B : ℕ)
    (hB : ∀ X : ∀ i : Fin k, Fin (d i) → F, rowColumnRigidity (vMatrixKronecker d X) r ≤ B) :
    rowColumnRigidity (piKronecker M) ((2 * dmax - 2) * r) ≤ B ^ (2 * dmax - 2) := by
  choose W X Y P Q hW hP hQ hM using fun i : Fin k ↦ exists_vMatrix_decomp (hd i) (M i)
  let L : ℕ := dmax - 1
  have hL : 1 ≤ L := by omega
  let eLast : ∀ i : Fin k, Fin (d i) := fun i ↦
    ⟨d i - 1, Nat.sub_lt (by have := hd i; omega) zero_lt_one⟩
  let Qpad : ∀ i : Fin k, Fin L → Matrix (Fin (d i)) (Fin (d i)) F := fun i j ↦
    if hj : j.val < d i - 1 then Q i ⟨j.val, hj⟩ else 1
  let Ppad : ∀ i : Fin k, Fin L → Matrix (Fin (d i)) (Fin (d i)) F := fun i j ↦
    if hj : j.val < d i - 1 then P i ⟨j.val, hj⟩ else 1
  let Ypad : ∀ i : Fin k, Fin L → Fin (d i) → F := fun i j ↦
    if hj : j.val < d i - 1 then Y i ⟨j.val, hj⟩ else Pi.single (eLast i) 1
  let Xpad : ∀ i : Fin k, Fin L → Fin (d i) → F := fun i j ↦
    if hj : j.val < d i - 1 then X i ⟨j.val, hj⟩ else Pi.single (eLast i) 1
  have hQpad_perm : ∀ (i : Fin k) (j : Fin L), IsPermMatrix (Qpad i j) := by
    intro i j
    dsimp only [Qpad]
    split_ifs with hj
    · exact hQ i ⟨j.val, hj⟩
    · exact isPermMatrix_one
  have hPpad_perm : ∀ (i : Fin k) (j : Fin L), IsPermMatrix (Ppad i j) := by
    intro i j
    dsimp only [Ppad]
    split_ifs with hj
    · exact hP i ⟨j.val, hj⟩
    · exact isPermMatrix_one
  have hM_pad : ∀ i : Fin k,
      M i = (List.ofFn fun j : Fin L ↦ Qpad i j * (vMatrix (d i) (Ypad i j))ᵀ).prod * W i *
        (List.ofFn fun j : Fin L ↦
          vMatrix (d i) (Xpad i ⟨L - 1 - j.val, by omega⟩) *
            Ppad i ⟨L - 1 - j.val, by omega⟩).prod := by
    intro i
    have hmiL : d i - 1 ≤ L := by have := hdi i; omega
    have hleft_pad : (List.ofFn fun j : Fin L ↦ Qpad i j * (vMatrix (d i) (Ypad i j))ᵀ).prod =
        (List.ofFn fun j : Fin (d i - 1) ↦ Q i j * (vMatrix (d i) (Y i j))ᵀ).prod := by
      have hcongr : (List.ofFn fun j : Fin L ↦ Qpad i j * (vMatrix (d i) (Ypad i j))ᵀ) =
          List.ofFn fun j : Fin L ↦
            if hj : j.val < d i - 1 then Q i ⟨j.val, hj⟩ * (vMatrix (d i) (Y i ⟨j.val, hj⟩))ᵀ
            else 1 := by
        refine congr_arg List.ofFn (funext fun j ↦ ?_)
        dsimp only [Qpad, Ypad]; split_ifs with hj
        · rfl
        · rw [vMatrix_single_last (by have := hd i; omega), Matrix.transpose_one, Matrix.mul_one]
      rw [hcongr]
      exact list_prod_ofFn_pad_left hmiL (fun j : Fin (d i - 1) ↦ Q i j * (vMatrix (d i) (Y i j))ᵀ)
    have hright_pad :
        (List.ofFn fun j : Fin L ↦
          vMatrix (d i) (Xpad i ⟨L - 1 - j.val, by omega⟩) *
            Ppad i ⟨L - 1 - j.val, by omega⟩).prod =
        (List.ofFn fun j : Fin (d i - 1) ↦
          vMatrix (d i) (X i ⟨d i - 2 - j.val, by omega⟩) *
            P i ⟨d i - 2 - j.val, by omega⟩).prod := by
      let f : Fin (d i - 1) → Matrix (Fin (d i)) (Fin (d i)) F :=
        fun j ↦ vMatrix (d i) (X i j) * P i j
      have hcongr1 : (List.ofFn fun j : Fin L ↦
          vMatrix (d i) (Xpad i ⟨L - 1 - j.val, by omega⟩) * Ppad i ⟨L - 1 - j.val, by omega⟩) =
          List.ofFn fun j : Fin L ↦
            (fun r' : Fin L ↦ if hr' : r'.val < d i - 1 then f ⟨r'.val, hr'⟩ else 1)
              ⟨L - 1 - j.val, by omega⟩ := by
        refine congr_arg List.ofFn (funext fun j ↦ ?_)
        dsimp only [Xpad, Ppad, f]; split_ifs with hr'
        · rfl
        · rw [vMatrix_single_last (by have := hd i; omega), Matrix.mul_one]
      have hcongr2 : (List.ofFn fun j : Fin (d i - 1) ↦
          vMatrix (d i) (X i ⟨d i - 2 - j.val, by omega⟩) * P i ⟨d i - 2 - j.val, by omega⟩) =
          List.ofFn fun j : Fin (d i - 1) ↦ f ⟨(d i - 1) - 1 - j.val, by omega⟩ := by
        refine congr_arg List.ofFn (funext fun j ↦ ?_)
        have hidx : (⟨d i - 2 - j.val, by omega⟩ : Fin (d i - 1)) =
            ⟨(d i - 1) - 1 - j.val, by omega⟩ := by ext; simp; omega
        simp only [f, hidx]
      rw [hcongr1, hcongr2]; exact list_prod_ofFn_pad_right hmiL f
    rw [hleft_pad, hright_pad]; exact hM i
  let leftList : List (Matrix (TupleIndex d) (TupleIndex d) F) :=
    List.ofFn fun j : Fin L ↦
      piKronecker (fun i : Fin k ↦ Qpad i j) * (vMatrixKronecker d (fun i : Fin k ↦ Ypad i j))ᵀ
  let rightList : List (Matrix (TupleIndex d) (TupleIndex d) F) :=
    List.ofFn fun j : Fin L ↦
      vMatrixKronecker d (fun i : Fin k ↦ Xpad i ⟨L - 1 - j.val, by omega⟩) *
        piKronecker (fun i : Fin k ↦ Ppad i ⟨L - 1 - j.val, by omega⟩)
  have hpi_eq : piKronecker M = leftList.prod * piKronecker W * rightList.prod := by
    have hM_fun : M = fun i : Fin k ↦
        (List.ofFn fun j : Fin L ↦ Qpad i j * (vMatrix (d i) (Ypad i j))ᵀ).prod * W i *
          (List.ofFn fun j : Fin L ↦
            vMatrix (d i) (Xpad i ⟨L - 1 - j.val, by omega⟩) *
              Ppad i ⟨L - 1 - j.val, by omega⟩).prod := funext hM_pad
    rw [hM_fun, ← piKronecker_mul, ← piKronecker_mul]
    congr 1
    · congr 1
      rw [piKronecker_list_prod L (fun i (j : Fin L) ↦ Qpad i j * (vMatrix (d i) (Ypad i j))ᵀ)]
      refine congr_arg List.prod (congr_arg List.ofFn (funext fun j ↦ ?_))
      rw [← piKronecker_mul, vMatrixKronecker_def, piKronecker_transpose]
    · rw [piKronecker_list_prod L (fun i (j : Fin L) ↦
        vMatrix (d i) (Xpad i ⟨L - 1 - j.val, by omega⟩) * Ppad i ⟨L - 1 - j.val, by omega⟩)]
      refine congr_arg List.prod (congr_arg List.ofFn (funext fun j ↦ ?_))
      rw [← piKronecker_mul, vMatrixKronecker_def]
  have hleft_rc : rowColumnRigidity leftList.prod (L * r) ≤ B ^ L := by
    rw [← (List.length_ofFn (f := fun j : Fin L ↦
      piKronecker (fun i : Fin k ↦ Qpad i j) * (vMatrixKronecker d (fun i : Fin k ↦ Ypad i j))ᵀ))]
    refine rowColumnRigidity_list_prod_le leftList r B fun A hA ↦ ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
    rw [rowColumnRigidity_mul_perm_left (isPermMatrix_piKronecker fun i ↦ hQpad_perm i j),
      rowColumnRigidity_transpose]
    exact hB _
  have hright_rc : rowColumnRigidity rightList.prod (L * r) ≤ B ^ L := by
    rw [← (List.length_ofFn (f := fun j : Fin L ↦
      vMatrixKronecker d (fun i : Fin k ↦ Xpad i ⟨L - 1 - j.val, by omega⟩) *
        piKronecker (fun i : Fin k ↦ Ppad i ⟨L - 1 - j.val, by omega⟩)))]
    refine rowColumnRigidity_list_prod_le rightList r B fun A hA ↦ ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
    rw [rowColumnRigidity_mul_perm_right _
      (isPermMatrix_piKronecker fun i ↦ hPpad_perm i ⟨L - 1 - j.val, by omega⟩)]
    exact hB _
  have hmid_rc : rowColumnRigidity (leftList.prod * piKronecker W) (L * r) ≤ B ^ L :=
    (rowColumnRigidity_mul_monomial_right leftList.prod
      (isDiag_isMonomialMatrix (isDiag_piKronecker hW)) (L * r)).trans hleft_rc
  have hexp_eq : L + L = 2 * dmax - 2 := by dsimp only [L]; omega
  have hrank_eq : (2 * dmax - 2) * r = L * r + L * r := by rw [← hexp_eq, Nat.add_mul]
  calc
    rowColumnRigidity (piKronecker M) ((2 * dmax - 2) * r)
      = rowColumnRigidity (leftList.prod * piKronecker W * rightList.prod) (L * r + L * r) := by
          rw [hpi_eq, hrank_eq]
    _ ≤ rowColumnRigidity (leftList.prod * piKronecker W) (L * r) *
          rowColumnRigidity rightList.prod (L * r) := rowColumnRigidity_mul_le _ _ _ _
    _ ≤ B ^ L * B ^ L := Nat.mul_le_mul hmid_rc hright_rc
    _ = B ^ (L + L) := (pow_add B L L).symm
    _ = B ^ (2 * dmax - 2) := by rw [hexp_eq]

/-- **Lemma 3.4 (`\label{lem:rigid-reduct-Gd}`)**: For uniform-size matrices
$M_0, \dots, M_{k-1} \in \mathbb{F}^{d \times d}$ ($d \ge 2$),
$$R_{\mathbb{F}}^{rc}\!\left(\bigotimes_{i=0}^{k-1} M_i, (2d - 2) r\right) \le
\left(\max_{X \in \mathbb{F}^{d \times k}} R_{\mathbb{F}}^{rc}(G_{d,k}(X), r)\right)^{2d - 2}.$$ -/
theorem rowColumnRigidity_uniformKronecker_le_vMatrix {F : Type*} [Field F] {d k : ℕ}
    (hd : 2 ≤ d) (M : Fin k → Matrix (Fin d) (Fin d) F) (r B : ℕ)
    (hB : ∀ X : Fin k → Fin d → F, rowColumnRigidity (vMatrixKroneckerUniform d k X) r ≤ B) :
    rowColumnRigidity (piKronecker (d := fun _ : Fin k ↦ d) M) ((2 * d - 2) * r) ≤
      B ^ (2 * d - 2) :=
  rowColumnRigidity_piKronecker_le_vMatrix (fun _ ↦ hd) hd (fun _ ↦ le_rfl) M r B
    fun X ↦ by simpa [vMatrixKroneckerUniform_def] using hB X

end RigidityReduction

/-! ### 2. General rigidity bound for V-matrix Kronecker products (Lemma 3.6) -/

section GeneralVMatrixBound

/-- Candidate column indices $T_r(\delta, x)$ for a non-low-score row `x`: tuples `y` not in
`highScoreSet d w δ` such that every coordinate satisfies `y_i = x_i` or `y_i = d_i - 1`. -/
noncomputable def rowCandidates {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (δ : ℝ)
    (x : TupleIndex d) : Finset (TupleIndex d) :=
  (Finset.univ \ highScoreSet d w δ).filter
    (fun y ↦ ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d i - 1)

/-- Definitional expansion of `rowCandidates`. -/
theorem rowCandidates_def {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (δ : ℝ)
    (x : TupleIndex d) :
    rowCandidates d w δ x =
      (Finset.univ \ highScoreSet d w δ).filter
        (fun y ↦ ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d i - 1) := by
  unfold rowCandidates; rfl

/-- Membership characterization for `rowCandidates`. -/
@[simp, grind =]
theorem mem_rowCandidates_iff {k : ℕ} {d : Fin k → ℕ} {w : ℕ → ℝ} {δ : ℝ}
    {x y : TupleIndex d} :
    y ∈ rowCandidates d w δ x ↔
      y ∉ highScoreSet d w δ ∧ ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d i - 1 := by
  simp [rowCandidates_def]

/-- Candidate row indices $T_c(\delta, y)$ for a non-high-score column `y`: tuples `x` not in
`lowScoreSet d w δ` such that every coordinate satisfies `y_i = x_i` or `y_i = d_i - 1`. -/
noncomputable def colCandidates {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (δ : ℝ)
    (y : TupleIndex d) : Finset (TupleIndex d) :=
  (Finset.univ \ lowScoreSet d w δ).filter
    (fun x ↦ ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d i - 1)

/-- Definitional expansion of `colCandidates`. -/
theorem colCandidates_def {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (δ : ℝ)
    (y : TupleIndex d) :
    colCandidates d w δ y =
      (Finset.univ \ lowScoreSet d w δ).filter
        (fun x ↦ ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d i - 1) := by
  unfold colCandidates; rfl

/-- Membership characterization for `colCandidates`. -/
@[simp, grind =]
theorem mem_colCandidates_iff {k : ℕ} {d : Fin k → ℕ} {w : ℕ → ℝ} {δ : ℝ}
    {x y : TupleIndex d} :
    x ∈ colCandidates d w δ y ↔
      x ∉ lowScoreSet d w δ ∧ ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d i - 1 := by
  simp [colCandidates_def]

/-- Maximum cardinality $M_r(\delta)$ of `rowCandidates d w δ x` over `x ∉ lowScoreSet d w δ`. -/
noncomputable def maxRowCandidates {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (δ : ℝ) : ℕ :=
  (Finset.univ \ lowScoreSet d w δ).sup (fun x ↦ (rowCandidates d w δ x).card)

/-- Definitional expansion of `maxRowCandidates`. -/
theorem maxRowCandidates_def {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (δ : ℝ) :
    maxRowCandidates d w δ =
      (Finset.univ \ lowScoreSet d w δ).sup (fun x ↦ (rowCandidates d w δ x).card) := by
  unfold maxRowCandidates; rfl

/-- Maximum cardinality $M_c(\delta)$ of `colCandidates d w δ y` over `y ∉ highScoreSet d w δ`. -/
noncomputable def maxColCandidates {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (δ : ℝ) : ℕ :=
  (Finset.univ \ highScoreSet d w δ).sup (fun y ↦ (colCandidates d w δ y).card)

/-- Definitional expansion of `maxColCandidates`. -/
theorem maxColCandidates_def {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (δ : ℝ) :
    maxColCandidates d w δ =
      (Finset.univ \ highScoreSet d w δ).sup (fun y ↦ (colCandidates d w δ y).card) := by
  unfold maxColCandidates; rfl

private lemma vMatrixKronecker_ne_zero_imp {k : ℕ} {F : Type*} [CommSemiring F]
    {d : Fin k → ℕ} {X : ∀ i : Fin k, Fin (d i) → F} {x y : TupleIndex d}
    (hne : vMatrixKronecker d X x y ≠ 0) :
    ∀ i : Fin k, (y i).val = (x i).val ∨ (y i).val = d i - 1 := by
  intro i
  have hi : vMatrix (d i) (X i) (x i) (y i) ≠ 0 := fun h0 ↦
    hne (by rw [vMatrixKronecker_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
  simp only [vMatrix_apply] at hi
  by_cases hlast : (y i).val = d i - 1
  · exact Or.inr hlast
  · simp only [hlast, ↓reduceIte] at hi
    by_cases heq : x i = y i
    · exact Or.inl (congr_arg Fin.val heq).symm
    · simp [heq] at hi

private lemma rank_rowColMask_le {α F : Type*} [Fintype α] [DecidableEq α] [Field F]
    (G : Matrix α α F) (R C : Finset α) :
    (Matrix.of fun x y ↦ if x ∈ R ∨ y ∈ C then G x y else 0).rank ≤ C.card + R.card := by
  let ER : Matrix α α F := Matrix.of fun x y ↦ if x ∈ R then G x y else 0
  let EC : Matrix α α F := Matrix.of fun x y ↦ if x ∉ R ∧ y ∈ C then G x y else 0
  have hsplit : (Matrix.of fun x y ↦ if x ∈ R ∨ y ∈ C then G x y else 0) = ER + EC := by
    ext x y; simp only [ER, EC, Matrix.add_apply, Matrix.of_apply]
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ C <;> simp [hx, hy]
  have hER_rank : ER.rank ≤ R.card := by
    let LR : Matrix α R F := Matrix.of fun x r ↦ if x = r.val then 1 else 0
    let MR : Matrix R α F := Matrix.of fun r y ↦ G r.val y
    have hfac : ER = LR * MR := by
      ext x y; simp only [ER, LR, MR, Matrix.of_apply, Matrix.mul_apply]
      by_cases hx : x ∈ R
      · simp only [hx, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨x, hx⟩ : R)]
        · simp
        · intro r _ hr; simp [show x ≠ r.val from fun h ↦ hr (Subtype.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ (⟨x, hx⟩ : R)) h
      · simp only [hx, ↓reduceIte]; symm
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [show x ≠ r.val from fun h ↦ hx (h ▸ r.2)]
    rw [hfac]
    exact (Matrix.rank_mul_le_right LR MR).trans (MR.rank_le_card_height.trans (by simp))
  have hEC_rank : EC.rank ≤ C.card := by
    let LC : Matrix α C F := Matrix.of fun x c ↦ if x ∉ R then G x c.val else 0
    let MC : Matrix C α F := Matrix.of fun c y ↦ if c.val = y then 1 else 0
    have hfac : EC = LC * MC := by
      ext x y; simp only [EC, LC, MC, Matrix.of_apply, Matrix.mul_apply]
      by_cases hy : y ∈ C
      · simp only [hy, and_true]
        rw [Finset.sum_eq_single (⟨y, hy⟩ : C)]
        · simp
        · intro c _ hc; simp [show c.val ≠ y from fun h ↦ hc (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ (⟨y, hy⟩ : C)) h
      · simp only [hy, and_false, ↓reduceIte]; symm
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp [show c.val ≠ y from fun h ↦ hy (h ▸ c.2)]
    rw [hfac]
    exact (Matrix.rank_mul_le_left LC MC).trans (LC.rank_le_card_width.trans (by simp))
  rw [hsplit, Nat.add_comm]
  exact (Matrix.rank_add_le ER EC).trans (Nat.add_le_add hER_rank hEC_rank)

/-- **Lemma 3.6 (`\label{lem:rig-general}`)**:
For any weight function $w$, threshold $\delta$, and tuple of vectors $X$,
$$R_{\mathbb{F}}^{rc}(G_{\vec{d}}(X), |\mathcal{C}(\delta)| + |\mathcal{R}(\delta)|) \le
\max(M_c(\delta), M_r(\delta)).$$ -/
theorem rowColumnRigidity_vMatrixKronecker_le {F : Type*} [Field F] {k : ℕ}
    {d : Fin k → ℕ} (w : ℕ → ℝ) (δ : ℝ) (X : ∀ i : Fin k, Fin (d i) → F) :
    rowColumnRigidity (vMatrixKronecker d X)
        ((highScoreSet d w δ).card + (lowScoreSet d w δ).card) ≤
      max (maxColCandidates d w δ) (maxRowCandidates d w δ) := by
  classical
  set G : Matrix (TupleIndex d) (TupleIndex d) F := vMatrixKronecker d X
  set C : Finset (TupleIndex d) := highScoreSet d w δ
  set R : Finset (TupleIndex d) := lowScoreSet d w δ
  set E : Matrix (TupleIndex d) (TupleIndex d) F :=
    Matrix.of fun x y ↦ if x ∈ R ∨ y ∈ C then G x y else 0
  set Z : Matrix (TupleIndex d) (TupleIndex d) F := G - E
  have hE_rank : (G - Z).rank ≤ C.card + R.card := by
    rw [show G - Z = E from sub_sub_cancel G E]; exact rank_rowColMask_le G R C
  have hZ_entry : ∀ x y : TupleIndex d, Z x y = if x ∈ R ∨ y ∈ C then 0 else G x y := by
    intro x y; simp only [Z, E, Matrix.sub_apply, Matrix.of_apply]; split_ifs <;> simp
  have hZ_supp : maxRowColSupport Z ≤
      max (maxColCandidates d w δ) (maxRowCandidates d w δ) := by
    refine maxRowColSupport_le_iff.mpr ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [rowSupportCard_eq_card_filter]
      by_cases hx : x ∈ R
      · have hemp : Finset.univ.filter (fun y : TupleIndex d ↦ Z x y ≠ 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro y _; simp [hZ_entry, hx]
        simp [hemp]
      · refine le_trans ?_ (le_max_right _ _)
        have hsub : Finset.univ.filter (fun y : TupleIndex d ↦ Z x y ≠ 0) ⊆
            rowCandidates d w δ x := by
          intro y hy
          have hy' : Z x y ≠ 0 := (Finset.mem_filter.mp hy).2
          rw [hZ_entry] at hy'
          have hyC : y ∉ C := fun h ↦ by simp [h] at hy'
          have hG : G x y ≠ 0 := fun h ↦ by simp [hx, hyC, h] at hy'
          exact mem_rowCandidates_iff.mpr ⟨hyC, vMatrixKronecker_ne_zero_imp hG⟩
        exact (Finset.card_le_card hsub).trans (by
          rw [maxRowCandidates_def]
          exact Finset.le_sup (f := fun x ↦ (rowCandidates d w δ x).card)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))
    · rw [colSupportCard_eq_card_filter]
      by_cases hy : y ∈ C
      · have hemp : Finset.univ.filter (fun x : TupleIndex d ↦ Z x y ≠ 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro x _; simp [hZ_entry, hy]
        simp [hemp]
      · refine le_trans ?_ (le_max_left _ _)
        have hsub : Finset.univ.filter (fun x : TupleIndex d ↦ Z x y ≠ 0) ⊆
            colCandidates d w δ y := by
          intro x hx
          have hx' : Z x y ≠ 0 := (Finset.mem_filter.mp hx).2
          rw [hZ_entry] at hx'
          have hxR : x ∉ R := fun h ↦ by simp [h] at hx'
          have hG : G x y ≠ 0 := fun h ↦ by simp [hxR, hy, h] at hx'
          exact mem_colCandidates_iff.mpr ⟨hxR, vMatrixKronecker_ne_zero_imp hG⟩
        exact (Finset.card_le_card hsub).trans (by
          rw [maxColCandidates_def]
          exact Finset.le_sup (f := fun y ↦ (colCandidates d w δ y).card)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩))
  exact (rowColumnRigidity_le_of_rank_le hE_rank).trans hZ_supp

/-- Splitting the row–column rigidity of an indexed Kronecker product `piKronecker M` along any
subset `S ⊆ Fin k` and its complement `Finset.univ \ S`. -/
theorem rowColumnRigidity_piKronecker_split {F : Type*} [Field F]
    {k : ℕ} (S : Finset (Fin k)) (d : Fin k → ℕ)
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F) (r : ℕ) :
    let Sc : Finset (Fin k) := Finset.univ \ S
    let eS : Fin S.card ≃ ↥S := S.equivFin.symm
    let eSc : Fin Sc.card ≃ ↥Sc := Sc.equivFin.symm
    rowColumnRigidity (piKronecker M) r =
      rowColumnRigidity
        (piKronecker (fun i : Fin S.card ↦ M (eS i).1) ⊗ₖ
          piKronecker (fun j : Fin Sc.card ↦ M (eSc j).1)) r := by
  intro Sc eS eSc
  classical
  let dS : Fin S.card → ℕ := fun i ↦ d (eS i).1
  let dSc : Fin Sc.card → ℕ := fun j ↦ d (eSc j).1
  let e : TupleIndex d ≃ TupleIndex dS × TupleIndex dSc :=
    { toFun := fun x ↦ (fun i ↦ x (eS i).1, fun j ↦ x (eSc j).1)
      invFun := fun p i ↦
        if h : i ∈ S then Fin.cast (by simp [dS, eS]) (p.1 (eS.symm ⟨i, h⟩))
        else Fin.cast (by simp [dSc, eSc])
          (p.2 (eSc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩))
      left_inv := fun x ↦ by
        ext i
        by_cases hi : i ∈ S
        · simp only [hi, dite_true, Fin.val_cast]
          exact congrArg (fun idx ↦ (x idx).1) (congrArg Subtype.val (eS.apply_symm_apply _))
        · simp only [hi, dite_false, Fin.val_cast]
          exact congrArg (fun idx ↦ (x idx).1) (congrArg Subtype.val (eSc.apply_symm_apply _))
      right_inv := fun p ↦ by
        ext i
        · simp only [(eS i).2, dite_true, Fin.val_cast]
          exact congrArg (fun idx ↦ (p.1 idx).1) (eS.symm_apply_apply i)
        · have hi_not : (eSc i).1 ∉ S := (Finset.mem_sdiff.mp (eSc i).2).2
          simp only [hi_not, dite_false, Fin.val_cast]
          exact congrArg (fun idx ↦ (p.2 idx).1)
            ((congrArg eSc.symm (Subtype.ext rfl)).trans (eSc.symm_apply_apply i)) }
  have hsub : Matrix.reindex e e (piKronecker M) =
      piKronecker (fun i : Fin S.card ↦ M (eS i).1) ⊗ₖ
        piKronecker (fun j : Fin Sc.card ↦ M (eSc j).1) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piKronecker_apply,
      Matrix.kronecker_apply, e, Equiv.coe_fn_symm_mk]
    have huniv : (Finset.univ : Finset (Fin k)) = S ∪ Sc :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ S)).symm
    rw [← Finset.prod_subset (Finset.subset_univ (S ∪ Sc))
        (fun x _ hx ↦ absurd (huniv ▸ Finset.mem_univ x) hx),
      Finset.prod_union disjoint_sdiff_self_right,
      ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sc,
      ← Fintype.prod_equiv eS (fun i : Fin S.card ↦ M (eS i).1 (x₁ i) (x₂ i)) _ (fun i ↦ by
        simp only [(eS i).2, dite_true]
        have hidx : eS.symm ⟨(eS i).1, (eS i).2⟩ = i := eS.symm_apply_apply i
        exact congrArg₂ (M (eS i).1)
          (Fin.ext (by simp only [Fin.val_cast]; exact congrArg (fun u ↦ (x₁ u).1) hidx.symm))
          (Fin.ext (by simp only [Fin.val_cast]; exact congrArg (fun u ↦ (x₂ u).1) hidx.symm))),
      ← Fintype.prod_equiv eSc (fun j : Fin Sc.card ↦ M (eSc j).1 (y₁ j) (y₂ j)) _ (fun j ↦ by
        have hj_not : (eSc j).1 ∉ S := (Finset.mem_sdiff.mp (eSc j).2).2
        simp only [hj_not, dite_false]
        have hidx : eSc.symm ⟨(eSc j).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_not⟩⟩ = j :=
          (congrArg eSc.symm (Subtype.ext rfl)).trans (eSc.symm_apply_apply j)
        exact congrArg₂ (M (eSc j).1)
          (Fin.ext (by simp only [Fin.val_cast]; exact congrArg (fun u ↦ (y₁ u).1) hidx.symm))
          (Fin.ext (by simp only [Fin.val_cast]; exact congrArg (fun u ↦ (y₂ u).1) hidx.symm)))]
  rw [← rowColumnRigidity_reindex e e, hsub]

end GeneralVMatrixBound

end Papers.arxiv_2103_05631
