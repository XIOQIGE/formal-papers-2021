module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel V. Khrapov, "Disorder solutions for
   the free energy of the Ising-like models", arXiv:2103.08425 (v1),
   https://arxiv.org/abs/2103.08425. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08425.NumericalBounds

/-!
# $\nu$-Dimensional Simplex, 2D Checkerboard-Triangular, and 3D Simplex Disorder Solutions

This module formalizes Sections 3, 3.1 (excluding the numerical example and Wu comparison in
`SimplexExamples`), and 3.2 of `arXiv:2103.08425v1`:
1. The $\nu$-dimensional unit simplex support $\mathcal{S}_\nu = \{0, e_1, \dots, e_\nu\}$
   (`simplexSupport`), its exact set-builder characterization (`simplexSupport_eq_set`), the
   disproof of the literal `simplex_nu` set-builder (`simplex_setBuilder_ne_simplexSupport`),
   $\Phi(\mathcal{S}_\nu) = \{0\}$ (`simplexSupport_phiSet`), the alternating eigenvector
   $V = (W_0, W_1, \dots, W_0, W_1)^T$ (`liftedEigenvector_simplex_alt`), general and even-spin
   $\nu$-D formulas, and $W_1$-gauge invariance (`simplex_gauge_invariance`).
2. The 2D checkerboard-triangular model (`simplex2DSupport`): 3-coupling closed forms
   (`chess_K0_eq`, `chess_K1_eq`, `chess_K01_eq`), reduced 4-equation system, free-energy limit,
   and paired-interaction reduction (`chess_paired_K01_eq`).
3. The 3D simplex model (`simplex3DSupport`): 8-equation reduced system, 7-coupling formulas,
   and even-spin reduction.

## Source correspondence

In `main.tex` (`arXiv:2103.08425v1`):
- ``--``: `simplexSupport`,
  `simplex_setBuilder_ne_simplexSupport`, `simplexSupport_eq_set`, `simplexSupport_phiSet`,
  `simplexProfile`, `liftedEigenvector_simplex_alt`, `rhsVec_simplex`,
  `disorderDerivedCoupling_simplex_eq`, `disorderLambdaMax_simplex_eq`,
  `tendsto_freeEnergy_simplex`, `simplex_gauge_invariance`,
  `disorderDerivedCoupling_simplex_even_odd_eq_zero`, `disorderDerivedCoupling_simplex_even_eq`,
  `rhsVec_simplex_even`.
- ``--``: `simplex2DSupport`,
  `chessFreeCoupling`, `rhsVec_simplex2D`, `chess_reduced_eigen_eq`, `chess_K0_eq`,
  `chess_K1_eq`, `chess_K01_eq`, `chess_lambdaMax_eq`, `tendsto_freeEnergy_chess`,
  `chess_paired_odd_eq_zero`, `chess_paired_K01_eq`, `tendsto_freeEnergy_chess_paired`.
- ``--``: `simplex3DSupport`,
  `reducedProfileVec_simplex3D_eq_formula`, `rhsVec_simplex3D`, `simplex3D_reduced_eigen_eq`,
  `simplex3D_K_eq`, `tendsto_freeEnergy_simplex3D`, `simplex3D_even_K_eq`, `rhsVec_simplex3D_even`.

## Formalization Notes

- `` writes $\{t \in \mathcal{L}_\nu : t_i \in \{0, 1\}\}$ (the $2^\nu$-vertex
  cube) instead of adding $\sum_{i=1}^\nu t_i \le 1$; `simplex_setBuilder_ne_simplexSupport`
  refutes the literal set-builder for all $\nu \ge 2$ and $L_i \ge 2$.
- `` requires $L_1 \ge 3$ whenever $\nu \ge 2$ (``,
  Figs. 1--2); for $L_1 = 2$ and $\nu \ge 2$, $\omega^2 = L_1 = 2 = \omega^1 + 1$, so $1 \in
  \Phi(\mathcal{S}_\nu)$.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. $\nu$-Dimensional Simplex Support and General Formulas (``) -/

section NuDSimplex

private lemma simplexSupport_strictMono {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) :
    StrictMono (Fin.cases (motive := fun _ ↦ ℕ) 0 (fun i ↦ latticeStride L i)) := by
  have hL_pos : ∀ i, 0 < L i := fun i ↦ lt_of_lt_of_le (by norm_num) (hL i)
  cases ν with
  | zero => exact fun a b hab ↦ absurd hab (by omega)
  | succ m =>
    refine Fin.strictMono_iff_lt_succ.mpr fun k ↦
      Fin.cases (motive := fun k ↦
        Fin.cases (motive := fun _ ↦ ℕ) 0 (fun i ↦ latticeStride L i) k.castSucc <
          Fin.cases (motive := fun _ ↦ ℕ) 0 (fun i ↦ latticeStride L i) k.succ)
        ?_ (fun j ↦ ?_) k
    · simp only [Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ]
      exact latticeStride_pos hL_pos _
    · rw [← Fin.succ_castSucc]
      simp only [Fin.cases_succ]
      rw [latticeStride_succ]
      have hpos : 0 < latticeStride L j.castSucc := latticeStride_pos hL_pos _
      have h2 : 2 ≤ L j.castSucc := hL _
      nlinarith

/-- The $\nu$-dimensional unit simplex support $\mathcal{S}_\nu = \{\omega^0, \dots, \omega^\nu\}$
with $\omega^0 = 0$ and $\omega^{k+1} = \prod_{j < k} L_j$ (``). -/
def simplexSupport {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) : Support ν where
  iMax := if h : 0 < ν then latticeStride L ⟨ν - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
  pos := Fin.cases 0 (fun i ↦ latticeStride L i)
  strictMono_pos := simplexSupport_strictMono L hL
  pos_zero := by simp
  pos_last := by
    cases ν with
    | zero => simp
    | succ m =>
      have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
      rw [dite_eq_left (Nat.succ_pos m), hlast, Fin.cases_succ]
      rfl

@[simp]
lemma simplexSupport_iMax {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) :
    (simplexSupport L hL).iMax =
      if h : 0 < ν then latticeStride L ⟨ν - 1, Nat.sub_lt h Nat.one_pos⟩ else 0 := by
  rw [simplexSupport]

@[simp]
lemma simplexSupport_pos_zero {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) :
    (simplexSupport L hL).pos 0 = 0 :=
  (simplexSupport L hL).pos_zero

@[simp]
lemma simplexSupport_pos_succ {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) (i : Fin ν) :
    (simplexSupport L hL).pos i.succ = latticeStride L i := by
  rw [simplexSupport]; rfl

private def simplexVertex {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) :
    Fin (ν + 1) → (∀ i : Fin ν, Fin (L i)) :=
  Fin.cases (fun i ↦ ⟨0, lt_of_lt_of_le (by norm_num) (hL i)⟩)
    (fun k i ↦ if i = k then ⟨1, lt_of_lt_of_le Nat.one_lt_two (hL i)⟩
      else ⟨0, lt_of_lt_of_le (by norm_num) (hL i)⟩)

private lemma latticeIdx_simplexVertex {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (j : Fin (ν + 1)) :
    (latticeIdx L (fun i ↦ lt_of_lt_of_le (by norm_num) (hL i))
      (simplexVertex L hL j)).1 = (simplexSupport L hL).pos j := by
  rw [latticeIdx_apply]
  refine Fin.cases (by simp [simplexVertex]) (fun k ↦ ?_) j
  simp only [simplexVertex, Fin.cases_succ, simplexSupport_pos_succ]
  have hterm : ∀ i : Fin ν,
      ((if i = k then (⟨1, lt_of_lt_of_le Nat.one_lt_two (hL i)⟩ : Fin (L i))
        else ⟨0, lt_of_lt_of_le (by norm_num) (hL i)⟩).1) * latticeStride L i =
        if i = k then latticeStride L k else 0 := fun i ↦ by
    split_ifs with hik <;> simp [hik]
  simp_rw [hterm]
  simp

lemma simplexSupport_pos_lt_latticeSize {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (j : Fin (ν + 1)) : (simplexSupport L hL).pos j < latticeSize L := by
  rw [← latticeIdx_simplexVertex L hL j]
  exact (latticeIdx L _ (simplexVertex L hL j)).isLt

lemma simplexSupport_iMax_lt_latticeSize {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) :
    (simplexSupport L hL).iMax < latticeSize L := by
  rw [← (simplexSupport L hL).pos_last]
  exact simplexSupport_pos_lt_latticeSize L hL (Fin.last ν)

/-- Exact characterization of the $\nu$-dimensional simplex vertices under `latticeIdx`
(`1`-simplex condition $\forall i, t_i \le 1$ together with $\sum_i t_i \le 1$). -/
theorem simplexSupport_eq_set {ν : ℕ} (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (t : ∀ i : Fin ν, Fin (L i)) :
    ((∀ i, (t i).1 ≤ 1) ∧ ∑ i : Fin ν, (t i).1 ≤ 1) ↔
      ∃ j : Fin (ν + 1),
        (latticeIdx L (fun i ↦ lt_of_lt_of_le (by norm_num) (hL i)) t).1 =
          (simplexSupport L hL).pos j := by
  let hL_pos : ∀ i, 0 < L i := fun i ↦ lt_of_lt_of_le (by norm_num) (hL i)
  constructor
  · rintro ⟨_, hsum⟩
    by_cases hzero : ∀ i : Fin ν, (t i).1 = 0
    · refine ⟨0, ?_⟩
      rw [latticeIdx_apply, simplexSupport_pos_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, zero_mul]
    · push Not at hzero
      obtain ⟨k, hk_ne⟩ := hzero
      have hk1 : (t k).1 = 1 := by
        have hle := Finset.single_le_sum (f := fun i ↦ (t i).1)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        omega
      have hother : ∀ i : Fin ν, i ≠ k → (t i).1 = 0 := fun i hik ↦ by
        have hsum2 := Finset.sum_le_sum_of_subset (f := fun j ↦ (t j).1)
          (Finset.subset_univ ({i, k} : Finset (Fin ν)))
        rw [Finset.sum_pair hik] at hsum2
        omega
      refine ⟨k.succ, ?_⟩
      rw [latticeIdx_apply, simplexSupport_pos_succ, Finset.sum_eq_single k]
      · rw [hk1, one_mul]
      · intro i _ hik; rw [hother i hik, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
  · rintro ⟨j, hj⟩
    have ht : t = simplexVertex L hL j :=
      (latticeIdx L hL_pos).injective (Fin.ext (by rw [hj, latticeIdx_simplexVertex]))
    subst ht
    refine Fin.cases (by simp [simplexVertex]) (fun k ↦ ⟨fun i ↦ ?_, ?_⟩) j
    · simp only [simplexVertex, Fin.cases_succ]; split_ifs <;> norm_num
    · simp only [simplexVertex, Fin.cases_succ]
      have hterm : ∀ i : Fin ν,
          ((if i = k then (⟨1, lt_of_lt_of_le Nat.one_lt_two (hL i)⟩ : Fin (L i))
            else ⟨0, hL_pos i⟩).1) = if i = k then 1 else 0 := fun i ↦ by split_ifs <;> simp
      simp_rw [hterm]
      simp

/-- **Erratum 1 disproof (``)**: for all $\nu \ge 2$ and $L_i \ge 2$, the
literal set-builder $\{t \in \mathcal{L}_\nu : \forall i,\, t_i \le 1\}$ has cardinality
$2^\nu \ne \nu + 1$ and contains `badVertex` with $t_1 = t_2 = 1$, which does not lie in
$\{\omega^0, \dots, \omega^\nu\}$. -/
theorem simplex_setBuilder_ne_simplexSupport {ν : ℕ} (hν : 2 ≤ ν)
    (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) :
    let hL_pos : ∀ i, 0 < L i := fun i ↦ lt_of_lt_of_le (by norm_num) (hL i)
    let literalSet : Finset (∀ i : Fin ν, Fin (L i)) :=
      Finset.univ.filter fun t ↦ ∀ i, (t i).1 ≤ 1
    let simplexSet : Finset (∀ i : Fin ν, Fin (L i)) :=
      Finset.univ.filter fun t ↦ (∀ i, (t i).1 ≤ 1) ∧ ∑ i : Fin ν, (t i).1 ≤ 1
    let badVertex : ∀ i : Fin ν, Fin (L i) :=
      fun i ↦ if i.1 < 2 then ⟨1, lt_of_lt_of_le Nat.one_lt_two (hL i)⟩ else ⟨0, hL_pos i⟩
    literalSet.card = 2 ^ ν ∧ literalSet.card ≠ ν + 1 ∧ simplexSet.card = ν + 1 ∧
      badVertex ∈ literalSet ∧
      ∀ j : Fin (ν + 1), (latticeIdx L hL_pos badVertex).1 ≠ (simplexSupport L hL).pos j := by
  intro hL_pos literalSet simplexSet badVertex
  have hlit_card : literalSet.card = 2 ^ ν := by
    let f : (Fin ν → Bool) → (∀ i : Fin ν, Fin (L i)) :=
      fun b i ↦ if b i then ⟨1, lt_of_lt_of_le Nat.one_lt_two (hL i)⟩ else ⟨0, hL_pos i⟩
    have hbij : literalSet.card = (Finset.univ : Finset (Fin ν → Bool)).card := by
      refine (Finset.card_bij (fun b _ ↦ f b) ?_ ?_ ?_).symm
      · intro b _; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun i ↦ by dsimp [f]; split_ifs <;> norm_num⟩
      · intro b₁ _ b₂ _ heq; ext i
        have hi := congrArg Fin.val (congrFun heq i)
        dsimp [f] at hi; cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp [hb₁, hb₂] at hi ⊢
      · intro t ht; rw [Finset.mem_filter] at ht
        refine ⟨fun i ↦ decide ((t i).1 = 1), Finset.mem_univ _, by
          ext i; dsimp [f]; have hle := ht.2 i
          by_cases h1 : (t i).1 = 1 <;> simp [h1]; omega⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hlt_pow : ν + 1 < 2 ^ ν := by
    have haux : ∀ n : ℕ, 2 ≤ n → n + 1 < 2 ^ n := fun n hn ↦ by
      refine Nat.le_induction (by norm_num) (fun k _ ih ↦ ?_) n hn
      rw [pow_succ]; omega
    exact haux ν hν
  have hsimp_card : simplexSet.card = ν + 1 := by
    have hbij : simplexSet.card = (Finset.univ : Finset (Fin (ν + 1))).card := by
      refine (Finset.card_bij (fun j _ ↦ simplexVertex L hL j) ?_ ?_ ?_).symm
      · intro j _; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (simplexSupport_eq_set L hL _).mpr
          ⟨j, latticeIdx_simplexVertex L hL j⟩⟩
      · intro j₁ _ j₂ _ heq
        have hidx := congrArg (fun t ↦ (latticeIdx L hL_pos t).1) heq
        rw [latticeIdx_simplexVertex, latticeIdx_simplexVertex] at hidx
        exact (simplexSupport L hL).strictMono_pos.injective hidx
      · intro t ht; rw [Finset.mem_filter] at ht
        obtain ⟨j, hj⟩ := (simplexSupport_eq_set L hL t).mp ht.2
        exact ⟨j, Finset.mem_univ _, (latticeIdx L hL_pos).injective
          (Fin.ext (by rw [hj, latticeIdx_simplexVertex]))⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hbad_mem : badVertex ∈ literalSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by dsimp [badVertex]; split_ifs <;> norm_num⟩
  have hbad_not : ∀ j : Fin (ν + 1),
      (latticeIdx L hL_pos badVertex).1 ≠ (simplexSupport L hL).pos j := by
    intro j hj
    have hset := (simplexSupport_eq_set L hL badVertex).mpr ⟨j, hj⟩
    let i0 : Fin ν := ⟨0, by omega⟩
    let i1 : Fin ν := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsum2 := Finset.sum_le_sum_of_subset (f := fun i ↦ (badVertex i).1)
      (Finset.subset_univ ({i0, i1} : Finset (Fin ν)))
    rw [Finset.sum_pair hne] at hsum2
    have h0 : (badVertex i0).1 = 1 := by simp [badVertex, i0]
    have h1 : (badVertex i1).1 = 1 := by simp [badVertex, i1]
    omega
  exact ⟨hlit_card, by omega, hsimp_card, hbad_mem, hbad_not⟩

lemma simplexSupport_zero_mem_phiSet {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL : ∀ i, 2 ≤ L i) :
    (⟨0, hν⟩ : Fin ν) ∈ (simplexSupport L hL).phiSet := by
  rw [Support.mem_phiSet_iff]
  cases ν with
  | zero => omega
  | succ m =>
    have h0 : (⟨0, hν⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0, Fin.castSucc_zero, simplexSupport_pos_zero, simplexSupport_pos_succ,
      latticeStride_zero]

/-- Shift-interior index set $\Phi(\mathcal{S}_\nu) = \{0\}$ (``),
assuming $L_1 \ge 3$ when $\nu \ge 2$ (``). -/
theorem simplexSupport_phiSet {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (hL0 : 2 ≤ ν → 3 ≤ L ⟨0, by omega⟩) :
    (simplexSupport L hL).phiSet = {⟨0, hν⟩} := by
  ext k
  rw [Finset.mem_singleton]
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ simplexSupport_zero_mem_phiSet hν L hL⟩
  rw [Support.mem_phiSet_iff] at hk
  by_contra hkne
  have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hkne (Fin.ext h0)
  have hν2 : 2 ≤ ν := by omega
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 2 := ⟨ν - 2, by omega⟩
  let j : Fin (m + 1) := ⟨k.1 - 1, by omega⟩
  have hk_eq : k = j.succ := Fin.ext (by simp [j]; omega)
  have hcast : j.succ.castSucc = (j.castSucc : Fin (m + 2)).succ := Fin.ext rfl
  rw [hk_eq, hcast, simplexSupport_pos_succ, simplexSupport_pos_succ, latticeStride_succ] at hk
  by_cases hj0 : j = 0
  · rw [hj0, Fin.castSucc_zero, latticeStride_zero, one_mul] at hk
    have h3 : 3 ≤ L 0 := hL0 hν2
    omega
  · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0)
    let p : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
    have hjp : j.castSucc = p.succ := Fin.ext (by simp [p]; omega)
    have hs2 : 2 ≤ latticeStride L j.castSucc := by
      rw [hjp, latticeStride_succ]
      have hs1 : 1 ≤ latticeStride L p.castSucc :=
        latticeStride_pos (fun i ↦ lt_of_lt_of_le (by norm_num) (hL i)) _
      have hLp : 2 ≤ L p.castSucc := hL _
      nlinarith
    have hLj : 2 ≤ L j.castSucc := hL _
    nlinarith

/-- Unique element $0 \in \Phi(\mathcal{S}_\nu)$ (`1 ≤ ν`). -/
def simplexZeroPhi {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i) :
    (simplexSupport L hL).phiSubtype :=
  ⟨⟨0, hν⟩, simplexSupport_zero_mem_phiSet hν L hL⟩

/-- Reduced eigenvector profile $W$ on $\Phi(\mathcal{S}_\nu) \to \mathrm{Bool}$ parameterized
by $(W_0, W_1)$ (``). -/
def simplexProfile {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (W₀ W₁ : ℝ) (τ : (simplexSupport L hL).phiSubtype → Bool) : ℝ :=
  if τ (simplexZeroPhi hν L hL) then W₀ else W₁

lemma simplexProfile_def {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (W₀ W₁ : ℝ) (τ : (simplexSupport L hL).phiSubtype → Bool) :
    simplexProfile hν L hL W₀ W₁ τ = if τ (simplexZeroPhi hν L hL) then W₀ else W₁ := by
  rw [simplexProfile]

lemma simplexProfile_pos {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) :
    ∀ τ, 0 < simplexProfile hν L hL W₀ W₁ τ := fun τ ↦ by
  rw [simplexProfile_def]; split_ifs <;> assumption

/-- Alternating eigenvector $\overrightarrow{V} = (W_0, W_1, \dots, W_0, W_1)^T$ indexed by
`Fin (2 ^ iMax)` (``). -/
theorem liftedEigenvector_simplex_alt {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (W₀ W₁ : ℝ) (p : Fin (2 ^ (simplexSupport L hL).iMax)) :
    liftedEigenvector (simplexSupport L hL) (simplexProfile hν L hL W₀ W₁)
        ((spinTupleToFinIdx (simplexSupport L hL).iMax).symm p) =
      if Even p.1 then W₀ else W₁ := by
  let M := (simplexSupport L hL).iMax
  have hM : 0 < M := (simplexSupport L hL).iMax_pos_of_one_le hν
  let s : Fin M → Bool := (spinTupleToFinIdx M).symm p
  have hp_eq : p.1 = ∑ k : Fin M, (if s k then 0 else 1) * 2 ^ k.1 := by
    rw [← congrArg Fin.val ((spinTupleToFinIdx M).apply_symm_apply p), spinTupleToFinIdx_apply]
  have hsplit : p.1 = (if s ⟨0, hM⟩ then 0 else 1) +
      ∑ k ∈ Finset.univ.erase ⟨0, hM⟩, (if s k then 0 else 1) * 2 ^ k.1 := by
    rw [hp_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hM⟩ : Fin M))]; simp
  obtain ⟨q, hq⟩ : 2 ∣ ∑ k ∈ Finset.univ.erase ⟨0, hM⟩, (if s k then 0 else 1) * 2 ^ k.1 :=
    Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_right
      (dvd_pow_self 2 fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)) _
  have heven_iff : Even p.1 ↔ s ⟨0, hM⟩ = true := by
    rw [hsplit, hq]; cases hs0 : s ⟨0, hM⟩ <;> simp [Nat.even_add]
  rw [liftedEigenvector_def, simplexProfile_def]
  have hidx_zero : (⟨(simplexSupport L hL).pos (simplexZeroPhi hν L hL).1.castSucc,
      (simplexSupport L hL).pos_lt_iMax _⟩ : Fin M) = ⟨0, hM⟩ := by
    ext
    change (simplexSupport L hL).pos (⟨0, hν⟩ : Fin ν).castSucc = 0
    have h0 : (⟨0, hν⟩ : Fin ν).castSucc = 0 := rfl
    rw [h0, simplexSupport_pos_zero]
  change (if s ⟨(simplexSupport L hL).pos (simplexZeroPhi hν L hL).1.castSucc,
      (simplexSupport L hL).pos_lt_iMax _⟩ then W₀ else W₁) = _
  rw [hidx_zero]
  by_cases hs0 : s ⟨0, hM⟩ = true
  · rw [ite_eq_left hs0, ite_eq_left (heven_iff.mpr hs0)]
  · have hs_f : s ⟨0, hM⟩ = false := Bool.eq_false_iff.mpr hs0
    rw [ite_eq_right (by simp [hs_f]), ite_eq_right (by rwa [heven_iff])]

@[simp]
lemma reducedProfileVec_simplex {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (W₀ W₁ : ℝ) (σ : Fin ν → Bool) :
    reducedProfileVec (simplexSupport L hL) (simplexProfile hν L hL W₀ W₁) σ =
      if σ ⟨0, hν⟩ then W₀ else W₁ := by
  rw [reducedProfileVec_def, simplexProfile_def]; rfl

@[simp]
lemma shiftedProfileVec_simplex {ν : ℕ} (hν : 2 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    (W₀ W₁ : ℝ) (σ : Fin ν → Bool) (σr : Bool) :
    shiftedProfileVec (simplexSupport L hL) (simplexProfile (by omega) L hL W₀ W₁)
        (fun k : Fin ν ↦ if hk : k.1 + 1 < ν then σ ⟨k.1 + 1, hk⟩ else σr) =
      if σ ⟨1, hν⟩ then W₀ else W₁ := by
  rw [shiftedProfileVec_def, simplexProfile_def]
  change (if (if h : (0 : ℕ) + 1 < ν then σ ⟨0 + 1, h⟩ else σr) then W₀ else W₁) = _
  rw [dite_eq_left (by omega : (0 : ℕ) + 1 < ν)]

/-- Simplified right-hand side `rhsVec` for $\nu \ge 2$ simplex models (``). -/
theorem rhsVec_simplex {ν : ℕ} (hν : 2 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (K_free : Finset (Fin ν) → ℝ)
    (σ : Fin ν → Bool) :
    rhsVec (simplexSupport L hL) (simplexProfile (by omega) L hL W₀ W₁) K_free σ =
      Real.log (∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free σ σr)) -
        Real.log (∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr)) +
        Real.log (if σ ⟨1, hν⟩ then W₀ else W₁) -
        Real.log (if σ ⟨0, by omega⟩ then W₀ else W₁) := by
  rw [rhsVec_def]
  have hsh1 : ∀ σr : Bool,
      shiftedProfileVec (simplexSupport L hL) (simplexProfile (by omega) L hL W₀ W₁)
          (fun k : Fin ν ↦ if hk : k.1 + 1 < ν then σ ⟨k.1 + 1, hk⟩ else σr) =
        if σ ⟨1, hν⟩ then W₀ else W₁ :=
    fun σr ↦ shiftedProfileVec_simplex hν L hL W₀ W₁ σ σr
  have hsh2 : ∀ σr : Bool,
      shiftedProfileVec (simplexSupport L hL) (simplexProfile (by omega) L hL W₀ W₁)
          (fun k : Fin ν ↦ if _ : k.1 + 1 < ν then true else σr) = W₀ := fun σr ↦ by
    simpa using shiftedProfileVec_simplex hν L hL W₀ W₁ (fun _ ↦ true) σr
  simp_rw [hsh1, hsh2, ← Finset.sum_mul, reducedProfileVec_simplex]
  simp only [↓reduceIte]
  have hsum1_pos : 0 < ∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free σ σr) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum2_pos : 0 < ∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw1_pos : 0 < if σ ⟨1, hν⟩ then W₀ else W₁ := by split_ifs <;> assumption
  rw [Real.log_mul hsum1_pos.ne' hw1_pos.ne', Real.log_mul hsum2_pos.ne' hW₀.ne']
  ring

/-- Explicit disorder couplings for the $\nu$-dimensional simplex (``). -/
theorem disorderDerivedCoupling_simplex_eq {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL : ∀ i, 2 ≤ L i) (W₀ W₁ : ℝ) (K_free : Finset (Fin ν) → ℝ) (S : NonemptySubset ν) :
    disorderDerivedCoupling (simplexSupport L hL) (simplexProfile hν L hL W₀ W₁) K_free S =
      -(∑ σ : NonAllTrueBool ν, isingSpinProd S.1 σ.1 *
          rhsVec (simplexSupport L hL) (simplexProfile hν L hL W₀ W₁) K_free σ.1) /
        (2 : ℝ) ^ ν :=
  disorderDerivedCoupling_def _ _ _ S

/-- Largest eigenvalue $\lambda_{\max}$ for the $\nu$-dimensional simplex ($\nu \ge 2$). -/
theorem disorderLambdaMax_simplex_eq {ν : ℕ} (hν : 2 ≤ ν) (L : Fin ν → ℕ)
    (hL : ∀ i, 2 ≤ L i) {W₀ : ℝ} (hW₀ : W₀ ≠ 0) (W₁ : ℝ) (K_free : Finset (Fin ν) → ℝ) :
    disorderLambdaMax (simplexSupport L hL) (simplexProfile (by omega) L hL W₀ W₁) K_free =
      Real.exp (∑ S : NonemptySubset ν,
          disorderDerivedCoupling (simplexSupport L hL)
            (simplexProfile (by omega) L hL W₀ W₁) K_free S) *
        ∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) := by
  rw [disorderLambdaMax_def]
  have hsh : ∀ σr : Bool,
      shiftedProfileVec (simplexSupport L hL) (simplexProfile (by omega) L hL W₀ W₁)
          (fun k : Fin ν ↦ if _ : k.1 + 1 < ν then true else σr) = W₀ := fun σr ↦ by
    simpa using shiftedProfileVec_simplex hν L hL W₀ W₁ (fun _ ↦ true) σr
  simp_rw [hsh, ← Finset.sum_mul, reducedProfileVec_simplex]
  simp only [↓reduceIte]
  field_simp [hW₀]

/-- Thermodynamic-limit free energy theorem for the $\nu$-dimensional simplex. -/
theorem tendsto_freeEnergy_simplex {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (K_free : Finset (Fin ν) → ℝ) :
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ ν (simplexSupport L hL)
            (combinedCoupling K_free (disorderDerivedCoupling (simplexSupport L hL)
              (simplexProfile hν L hL W₀ W₁) K_free))))
      atTop (𝓝 (Real.log (disorderLambdaMax (simplexSupport L hL)
        (simplexProfile hν L hL W₀ W₁) K_free))) :=
  tendsto_freeEnergy_disorder hν (simplexSupport L hL)
    (simplexProfile_pos hν L hL hW₀ hW₁) K_free

private lemma sum_isingSpinProd_mul_eq_ite {n : ℕ} (A B : Finset (Fin n)) :
    ∑ σ : Fin n → Bool, isingSpinProd A σ * isingSpinProd B σ =
      if A = B then (2 : ℝ) ^ n else 0 := by
  simp_rw [isingSpinProd_mul A B]
  split_ifs with hAB
  · subst hAB; rw [symmDiff_self]; simp [isingSpinProd_empty]
  · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hAB (symmDiff_eq_empty.mp h0)
    let τ : (Fin n → Bool) → (Fin n → Bool) := fun σ ↦ Function.update σ k (!σ k)
    have hτ_inv : Function.Involutive τ := fun σ ↦ by ext i; by_cases hi : i = k <;> simp [τ, hi]
    have hflip : ∀ σ : Fin n → Bool,
        isingSpinProd (symmDiff A B) (τ σ) = -isingSpinProd (symmDiff A B) σ := fun σ ↦ by
      simp only [isingSpinProd_def]
      rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk]
      have hrest : (∏ i ∈ (symmDiff A B).erase k, isingSpin (τ σ i)) =
          ∏ i ∈ (symmDiff A B).erase k, isingSpin (σ i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [τ, (Finset.mem_erase.mp hi).1]
      rw [hrest]; simp [τ]
    have hsum := Fintype.sum_equiv hτ_inv.toPerm
      (fun σ ↦ -isingSpinProd (symmDiff A B) σ)
      (fun σ ↦ isingSpinProd (symmDiff A B) σ) (fun σ ↦ (hflip σ).symm)
    rw [Finset.sum_neg_distrib] at hsum
    linarith

private lemma sum_nonAllTrue_mul_rhsVec_eq {r : ℕ} (ω : Support r)
    (W : (ω.phiSubtype → Bool) → ℝ) (K_free : Finset (Fin r) → ℝ) (S : NonemptySubset r) :
    ∑ σ : NonAllTrueBool r, isingSpinProd S.1 σ.1 * rhsVec ω W K_free σ.1 =
      ∑ σ : Fin r → Bool, isingSpinProd S.1 σ * rhsVec ω W K_free σ := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun σ : Fin r → Bool ↦ σ ≠ fun _ ↦ true)
    (fun σ ↦ isingSpinProd S.1 σ * rhsVec ω W K_free σ)]
  have hzero : ∑ σ : { σ : Fin r → Bool // ¬ (σ ≠ fun _ ↦ true) },
      isingSpinProd S.1 σ.1 * rhsVec ω W K_free σ.1 = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ by rw [not_not.mp σ.2, rhsVec_all_true, mul_zero]
  rw [hzero, add_zero]

/-- **General $\nu$-D $W_1$-gauge invariance**: for $\nu \ge 2$, positive $W_0, W_1, W_1'$, and
any `K_free`, changing $W_1 \mapsto W_1'$ shifts $K_{\omega^0}$ by $-\frac{1}{2}\ln(W_1'/W_1)$,
shifts $K_{\omega^1}$ by $+\frac{1}{2}\ln(W_1'/W_1)$, preserves $K_{\omega^0} + K_{\omega^1}$,
preserves all other `disorderDerivedCoupling` entries, and preserves `disorderLambdaMax`. -/
theorem simplex_gauge_invariance {ν : ℕ} (hν : 2 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W₀ W₁ W₁' : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hW₁' : 0 < W₁')
    (K_free : Finset (Fin ν) → ℝ) :
    let K := disorderDerivedCoupling (simplexSupport L hL)
      (simplexProfile (by omega) L hL W₀ W₁) K_free
    let K' := disorderDerivedCoupling (simplexSupport L hL)
      (simplexProfile (by omega) L hL W₀ W₁') K_free
    let S₀ : NonemptySubset ν := ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _⟩
    let S₁ : NonemptySubset ν := ⟨{⟨1, hν⟩}, Finset.singleton_nonempty _⟩
    K' S₀ = K S₀ - (1 / 2 : ℝ) * Real.log (W₁' / W₁) ∧
      K' S₁ = K S₁ + (1 / 2 : ℝ) * Real.log (W₁' / W₁) ∧
      K' S₀ + K' S₁ = K S₀ + K S₁ ∧
      (∀ S : NonemptySubset ν, S ≠ S₀ → S ≠ S₁ → K' S = K S) ∧
      disorderLambdaMax (simplexSupport L hL)
          (simplexProfile (by omega) L hL W₀ W₁') K_free =
        disorderLambdaMax (simplexSupport L hL)
          (simplexProfile (by omega) L hL W₀ W₁) K_free := by
  intro K K' S₀ S₁
  have hlog_diff : ∀ b : Bool,
      Real.log (if b then W₀ else W₁') - Real.log (if b then W₀ else W₁) =
        (1 - isingSpin b) / 2 * Real.log (W₁' / W₁) := fun b ↦ by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, isingSpin_false, Real.log_div hW₁'.ne' hW₁.ne']
      ring
    · simp only [↓reduceIte, isingSpin_true]; ring
  have hrhs_diff : ∀ σ : Fin ν → Bool,
      rhsVec (simplexSupport L hL) (simplexProfile (by omega) L hL W₀ W₁') K_free σ -
        rhsVec (simplexSupport L hL) (simplexProfile (by omega) L hL W₀ W₁) K_free σ =
        (1 / 2 : ℝ) * (isingSpinProd S₀.1 σ - isingSpinProd S₁.1 σ) * Real.log (W₁' / W₁) := by
    intro σ
    rw [rhsVec_simplex hν L hL hW₀ hW₁' K_free σ, rhsVec_simplex hν L hL hW₀ hW₁ K_free σ]
    have h1 := hlog_diff (σ ⟨1, hν⟩); have h0 := hlog_diff (σ ⟨0, by omega⟩)
    rw [isingSpinProd_singleton, isingSpinProd_singleton]; linarith
  have hK_diff : ∀ S : NonemptySubset ν,
      K' S - K S = -(1 / 2 : ℝ) * Real.log (W₁' / W₁) *
          ((if S.1 = S₀.1 then (2 : ℝ) ^ ν else 0) -
            (if S.1 = S₁.1 then (2 : ℝ) ^ ν else 0)) / (2 : ℝ) ^ ν := by
    intro S
    dsimp [K', K]
    rw [disorderDerivedCoupling_def, disorderDerivedCoupling_def,
      sum_nonAllTrue_mul_rhsVec_eq, sum_nonAllTrue_mul_rhsVec_eq, ← sub_div]
    have hsub :
        -∑ σ : Fin ν → Bool, isingSpinProd S.1 σ * rhsVec (simplexSupport L hL)
            (simplexProfile (by omega) L hL W₀ W₁') K_free σ -
          -∑ σ : Fin ν → Bool, isingSpinProd S.1 σ * rhsVec (simplexSupport L hL)
            (simplexProfile (by omega) L hL W₀ W₁) K_free σ =
          -∑ σ : Fin ν → Bool, (1 / 2 : ℝ) * Real.log (W₁' / W₁) *
            (isingSpinProd S.1 σ * isingSpinProd S₀.1 σ -
              isingSpinProd S.1 σ * isingSpinProd S₁.1 σ) := by
      rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hdiff :
          rhsVec (simplexSupport L hL) (simplexProfile (by omega) L hL W₀ W₁) K_free σ -
            rhsVec (simplexSupport L hL) (simplexProfile (by omega) L hL W₀ W₁') K_free σ =
            -((1 / 2 : ℝ) * (isingSpinProd S₀.1 σ - isingSpinProd S₁.1 σ) *
              Real.log (W₁' / W₁)) := by
        linarith [hrhs_diff σ]
      rw [← mul_sub, hdiff]; ring
    rw [hsub, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_isingSpinProd_mul_eq_ite,
      sum_isingSpinProd_mul_eq_ite]
    ring
  have hpow_ne : (2 : ℝ) ^ ν ≠ 0 := by positivity
  have hS01 : S₀.1 ≠ S₁.1 := by
    intro heq
    have hmem : (⟨0, by omega⟩ : Fin ν) ∈ S₁.1 := heq ▸ Finset.mem_singleton_self _
    have hval := congrArg Fin.val (Finset.mem_singleton.mp hmem)
    dsimp [S₁] at hval; omega
  have hK0 : K' S₀ = K S₀ - (1 / 2 : ℝ) * Real.log (W₁' / W₁) := by
    have h := hK_diff S₀
    rw [ite_eq_left rfl, ite_eq_right hS01, sub_zero] at h
    have hs : -(1 / 2 : ℝ) * Real.log (W₁' / W₁) * (2 : ℝ) ^ ν / (2 : ℝ) ^ ν =
        -(1 / 2 : ℝ) * Real.log (W₁' / W₁) := by field_simp [hpow_ne]
    linarith
  have hK1 : K' S₁ = K S₁ + (1 / 2 : ℝ) * Real.log (W₁' / W₁) := by
    have h := hK_diff S₁
    rw [ite_eq_right hS01.symm, ite_eq_left rfl, zero_sub] at h
    have hs : -(1 / 2 : ℝ) * Real.log (W₁' / W₁) * -(2 : ℝ) ^ ν / (2 : ℝ) ^ ν =
        (1 / 2 : ℝ) * Real.log (W₁' / W₁) := by field_simp [hpow_ne]
    linarith
  have hKother : ∀ S : NonemptySubset ν, S ≠ S₀ → S ≠ S₁ → K' S = K S := fun S h0 h1 ↦ by
    have h := hK_diff S
    rw [ite_eq_right (fun e ↦ h0 (Subtype.ext e)), ite_eq_right (fun e ↦ h1 (Subtype.ext e)),
      sub_self, mul_zero, zero_div] at h
    linarith
  have hsum_eq : ∑ S : NonemptySubset ν, K' S = ∑ S : NonemptySubset ν, K S := by
    have hS_ne : S₀ ≠ S₁ := fun e ↦ hS01 (congrArg Subtype.val e)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ S₀)]
    have h1_mem : S₁ ∈ Finset.univ.erase S₀ := Finset.mem_erase.mpr ⟨hS_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h1_mem]
    have hrest : ∑ S ∈ (Finset.univ.erase S₀).erase S₁, K' S =
        ∑ S ∈ (Finset.univ.erase S₀).erase S₁, K S :=
      Finset.sum_congr rfl fun S hS ↦ hKother S
        (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1 (Finset.mem_erase.mp hS).1
    rw [hrest, ← add_assoc, ← add_assoc, hK0, hK1]; ring
  have hlam : disorderLambdaMax (simplexSupport L hL)
        (simplexProfile (by omega) L hL W₀ W₁') K_free =
      disorderLambdaMax (simplexSupport L hL)
        (simplexProfile (by omega) L hL W₀ W₁) K_free := by
    rw [disorderLambdaMax_simplex_eq hν L hL hW₀.ne' W₁' K_free,
      disorderLambdaMax_simplex_eq hν L hL hW₀.ne' W₁ K_free]
    change Real.exp (∑ S : NonemptySubset ν, K' S) * _ =
      Real.exp (∑ S : NonemptySubset ν, K S) * _
    rw [hsum_eq]
  exact ⟨hK0, hK1, by linarith, hKother, hlam⟩

theorem isCentSymmProfile_simplexProfile_self {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL : ∀ i, 2 ≤ L i) (W₀ : ℝ) : IsCentSymmProfile (simplexProfile hν L hL W₀ W₀) := by
  rw [IsCentSymmProfile_def]; intro τ
  rw [simplexProfile_def, simplexProfile_def, flipSpinTuple_apply]; split_ifs <;> rfl

/-- Simplified `rhsVec` for even-spin $\nu$-D simplex models (``). -/
theorem rhsVec_simplex_even {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) (hL : ∀ i, 2 ≤ L i)
    {W₀ : ℝ} (hW₀ : 0 < W₀) (K_free : Finset (Fin ν) → ℝ) (σ : Fin ν → Bool) :
    rhsVec (simplexSupport L hL) (simplexProfile hν L hL W₀ W₀) K_free σ =
      Real.log (∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free σ σr)) -
        Real.log (∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr)) := by
  rw [rhsVec_def]
  have hconst : ∀ τ : (simplexSupport L hL).phiSubtype → Bool,
      simplexProfile hν L hL W₀ W₀ τ = W₀ := fun τ ↦ by rw [simplexProfile_def]; split_ifs <;> rfl
  simp_rw [shiftedProfileVec_def, reducedProfileVec_def, hconst, ← Finset.sum_mul]
  have h1 : 0 < ∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free σ σr) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have h2 : 0 < ∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [Real.log_mul h1.ne' hW₀.ne', Real.log_mul h2.ne' hW₀.ne']; ring

theorem disorderDerivedCoupling_simplex_even_odd_eq_zero {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL : ∀ i, 2 ≤ L i) (W₀ : ℝ) {K_free : Finset (Fin ν) → ℝ}
    (hK_free : IsEvenFreeCoupling K_free) {S : NonemptySubset ν} (hodd : Odd S.1.card) :
    disorderDerivedCoupling (simplexSupport L hL) (simplexProfile hν L hL W₀ W₀) K_free S = 0 :=
  disorderDerivedCoupling_odd_eq_zero _ (isCentSymmProfile_simplexProfile_self hν L hL W₀)
    hK_free hodd

/-- Halved even-spin formula for the $\nu$-D simplex (``). -/
theorem disorderDerivedCoupling_simplex_even_eq {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL : ∀ i, 2 ≤ L i) (W₀ : ℝ) {K_free : Finset (Fin ν) → ℝ}
    (hK_free : IsEvenFreeCoupling K_free) {S : NonemptySubset ν} (heven : Even S.1.card) :
    disorderDerivedCoupling (simplexSupport L hL) (simplexProfile hν L hL W₀ W₀) K_free S =
      -(∑ τ : Fin (ν - 1) → Bool,
          let στ : Fin ν → Bool := fun i ↦ if h : i.1 < ν - 1 then τ ⟨i.1, h⟩ else true
          isingSpinProd S.1 στ * rhsVec (simplexSupport L hL)
            (simplexProfile hν L hL W₀ W₀) K_free στ) /
        (2 : ℝ) ^ (ν - 1) :=
  disorderDerivedCoupling_even_eq_half_sum hν _
    (isCentSymmProfile_simplexProfile_self hν L hL W₀) hK_free heven

end NuDSimplex

/-! ### 2. 2D Checkerboard-Triangular Model (``) -/

section CheckerboardTriangular

/-- 2D checkerboard-triangular simplex support $\mathcal{S}_2 = \{\omega^0, \omega^1, \omega^2\}$
with $\omega^0 = 0, \omega^1 = 1, \omega^2 = L_1$. -/
abbrev simplex2DSupport (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) : Support 2 :=
  simplexSupport ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩)

lemma simplex2DSupport_iMax (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) :
    (simplex2DSupport L₁ L₂ hL₁ hL₂).iMax = L₁ := by
  simp only [simplex2DSupport, simplexSupport_iMax, Nat.zero_lt_succ, ↓reduceDIte,
    latticeStride_def]
  have hf : (univ.filter fun j : Fin 2 ↦ j < ⟨2 - 1, by decide⟩) = {0} := by decide
  rw [hf, Finset.prod_singleton]; rfl

/-- Free boundary coupling `K_free : Finset (Fin 2) → ℝ` encoding
$(K_{\omega^2}, K_{\omega^0 \omega^2}, K_{\omega^1 \omega^2}, K_{\omega^0 \omega^1 \omega^2})$
for the 2D checkerboard-triangular Hamiltonian (``). -/
def chessFreeCoupling (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) (T : Finset (Fin 2)) : ℝ :=
  if T = ∅ then K₂ else if T = {0} then K₀₂ else if T = {1} then K₁₂ else K₀₁₂

@[simp] lemma chessFreeCoupling_empty (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) :
    chessFreeCoupling K₂ K₀₂ K₁₂ K₀₁₂ ∅ = K₂ := by rw [chessFreeCoupling]; simp

@[simp] lemma chessFreeCoupling_zero (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) :
    chessFreeCoupling K₂ K₀₂ K₁₂ K₀₁₂ {0} = K₀₂ := by
  rw [chessFreeCoupling]; simp [Finset.singleton_ne_empty]

@[simp] lemma chessFreeCoupling_one (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) :
    chessFreeCoupling K₂ K₀₂ K₁₂ K₀₁₂ {1} = K₁₂ := by
  have h1 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h2 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  rw [chessFreeCoupling]; simp [h1, h2]

@[simp] lemma chessFreeCoupling_univ (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) :
    chessFreeCoupling K₂ K₀₂ K₁₂ K₀₁₂ {0, 1} = K₀₁₂ := by
  have h1 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h2 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have h3 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  rw [chessFreeCoupling]; simp [h1, h2, h3]

private def fin2PairEquiv : Bool × Bool ≃ (Fin 2 → Bool) where
  toFun p := ![p.1, p.2]
  invFun σ := (σ 0, σ 1)
  left_inv _ := rfl
  right_inv σ := by ext i; fin_cases i <;> rfl

private def finsetFin2Equiv : Bool × Bool ≃ Finset (Fin 2) where
  toFun
    | (false, false) => ∅
    | (true, false) => {0}
    | (false, true) => {1}
    | (true, true) => {0, 1}
  invFun T := (decide ((0 : Fin 2) ∈ T), decide ((1 : Fin 2) ∈ T))
  left_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide
  right_inv T := by
    ext i; fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ T <;>
      by_cases h1 : (1 : Fin 2) ∈ T <;> simp [h0, h1]

private lemma freeBoundaryEnergy_fin2_eq (K_free : Finset (Fin 2) → ℝ)
    (σ : Fin 2 → Bool) (σ₂ : Bool) :
    freeBoundaryEnergy K_free σ σ₂ =
      (K_free ∅ + K_free {0} * isingSpin (σ 0) + K_free {1} * isingSpin (σ 1) +
        K_free {0, 1} * isingSpin (σ 0) * isingSpin (σ 1)) * isingSpin σ₂ := by
  rw [freeBoundaryEnergy_def, ← Fintype.sum_equiv finsetFin2Equiv _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [finsetFin2Equiv, Equiv.coe_fn_mk, isingSpinProd_def, Finset.prod_empty,
    Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- Right-hand side $A_{(\sigma_0, \sigma_1)}$ (``) for the 2D simplex. -/
theorem rhsVec_simplex2D (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (K_free : Finset (Fin 2) → ℝ)
    (s₀ s₁ : Bool) :
    let x := K_free ∅ + K_free {0} * isingSpin s₀ + K_free {1} * isingSpin s₁ +
      K_free {0, 1} * isingSpin s₀ * isingSpin s₁
    let xpp := K_free ∅ + K_free {0} + K_free {1} + K_free {0, 1}
    rhsVec (simplex2DSupport L₁ L₂ hL₁ hL₂)
        (simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁)
        K_free ![s₀, s₁] =
      Real.log (Real.exp x + Real.exp (-x)) - Real.log (Real.exp xpp + Real.exp (-xpp)) +
        Real.log (if s₁ then W₀ else W₁) - Real.log (if s₀ then W₀ else W₁) := by
  dsimp only
  rw [rhsVec_simplex (by omega) _ _ hW₀ hW₁]
  simp only [Fintype.sum_bool, freeBoundaryEnergy_fin2_eq, isingSpin_true, isingSpin_false,
    mul_one, mul_neg, Matrix.cons_val]
  rfl

/-- Explicit 4-equation reduced eigenvalue system (``). -/
theorem chess_reduced_eigen_eq (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (K_free : Finset (Fin 2) → ℝ)
    (p : Fin (simplex2DSupport L₁ L₂ hL₁ hL₂).iMax → Bool) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁
    let K := combinedCoupling K_free (disorderDerivedCoupling ω W K_free)
    (transferMatrix ω K *ᵥ liftedEigenvector ω W) p =
      disorderLambdaMax ω W K_free *
        (if p ⟨0, ω.iMax_pos_of_one_le (by decide)⟩ then W₀ else W₁) := by
  intro ω W K
  have h := congrFun (transferMatrix_mulVec_liftedEigenvector (by omega) ω
    (simplexProfile_pos (by omega) _ _ hW₀ hW₁) K_free) p
  rw [h, Pi.smul_apply, smul_eq_mul, liftedEigenvector_def, simplexProfile_def]
  congr 2

private lemma chess_K_expand (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (W₀ W₁ : ℝ) (K_free : Finset (Fin 2) → ℝ) (S : NonemptySubset 2) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁
    disorderDerivedCoupling ω W K_free S =
      -(isingSpinProd S.1 ![false, true] * rhsVec ω W K_free ![false, true] +
        isingSpinProd S.1 ![true, false] * rhsVec ω W K_free ![true, false] +
        isingSpinProd S.1 ![false, false] * rhsVec ω W K_free ![false, false]) / 4 := by
  intro ω W
  rw [disorderDerivedCoupling_def, sum_nonAllTrue_mul_rhsVec_eq,
    ← Fintype.sum_equiv fin2PairEquiv _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have htrue : fin2PairEquiv (true, true) = fun _ : Fin 2 ↦ true := by
    ext i; fin_cases i <;> rfl
  have hpp : rhsVec ω W K_free (fin2PairEquiv (true, true)) = 0 := by
    rw [htrue, rhsVec_all_true]
  have h10 : fin2PairEquiv (true, false) = ![true, false] := rfl
  have h01 : fin2PairEquiv (false, true) = ![false, true] := rfl
  have h00 : fin2PairEquiv (false, false) = ![false, false] := rfl
  rw [hpp, h10, h01, h00, mul_zero, zero_add]; norm_num; ring

/-- Explicit $K_{\omega^0}$ formula (``). -/
theorem chess_K0_eq (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (W₀ W₁ : ℝ) (K_free : Finset (Fin 2) → ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁
    disorderDerivedCoupling ω W K_free ⟨{0}, Finset.singleton_nonempty 0⟩ =
      -(1 / 4 : ℝ) * ((-1) * rhsVec ω W K_free ![false, true] +
        (1) * rhsVec ω W K_free ![true, false] + (-1) * rhsVec ω W K_free ![false, false]) := by
  dsimp only; rw [chess_K_expand]; simp; ring

/-- Explicit $K_{\omega^1}$ formula (``). -/
theorem chess_K1_eq (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (W₀ W₁ : ℝ) (K_free : Finset (Fin 2) → ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁
    disorderDerivedCoupling ω W K_free ⟨{1}, Finset.singleton_nonempty 1⟩ =
      -(1 / 4 : ℝ) * ((1) * rhsVec ω W K_free ![false, true] +
        (-1) * rhsVec ω W K_free ![true, false] + (-1) * rhsVec ω W K_free ![false, false]) := by
  dsimp only; rw [chess_K_expand]; simp; ring

/-- Explicit $K_{\omega^0 \omega^1}$ formula (``). -/
theorem chess_K01_eq (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (W₀ W₁ : ℝ) (K_free : Finset (Fin 2) → ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁
    disorderDerivedCoupling ω W K_free ⟨{0, 1}, ⟨0, by simp⟩⟩ =
      -(1 / 4 : ℝ) * ((-1) * (1) * rhsVec ω W K_free ![false, true] +
        (1) * (-1) * rhsVec ω W K_free ![true, false] +
        (-1) * (-1) * rhsVec ω W K_free ![false, false]) := by
  dsimp only; rw [chess_K_expand]
  simp only [isingSpinProd_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    Matrix.cons_val, isingSpin_false, isingSpin_true]
  ring

/-- Explicit formula for $\lambda_{\max}$ in the 2D checkerboard-triangular model. -/
theorem chess_lambdaMax_eq (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {W₀ : ℝ} (hW₀ : W₀ ≠ 0) (W₁ : ℝ) (K_free : Finset (Fin 2) → ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁
    let K_sub := disorderDerivedCoupling ω W K_free
    let S₀ : NonemptySubset 2 := ⟨{0}, Finset.singleton_nonempty 0⟩
    let S₁ : NonemptySubset 2 := ⟨{1}, Finset.singleton_nonempty 1⟩
    let S₀₁ : NonemptySubset 2 := ⟨{0, 1}, ⟨0, by simp⟩⟩
    let xpp := K_free ∅ + K_free {0} + K_free {1} + K_free {0, 1}
    disorderLambdaMax ω W K_free =
      Real.exp (K_sub S₀ + K_sub S₁ + K_sub S₀₁) * (Real.exp xpp + Real.exp (-xpp)) := by
  intro ω W K_sub S₀ S₁ S₀₁ xpp
  rw [disorderLambdaMax_simplex_eq (by omega) _ _ hW₀ W₁ K_free]
  let e_sub : NonemptySubset 2 ≃ Fin 3 :=
    { toFun := fun S ↦ if S.1 = {0} then 0 else if S.1 = {1} then 1 else 2
      invFun := ![S₀, S₁, S₀₁]
      left_inv := fun ⟨S, hS⟩ ↦ Subtype.ext (by
        by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
        · have hS01 : S = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1]
          have hne0 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
          have hne1 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
          simp [hS01, hne0, hne1, S₀₁]
        · have hS0 : S = {0} := by ext x; fin_cases x <;> simp [h0, h1]
          simp [hS0, S₀]
        · have hS1 : S = {1} := by ext x; fin_cases x <;> simp [h0, h1]
          have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
          simp [hS1, h10, S₁]
        · exfalso; obtain ⟨a, ha⟩ := hS; fin_cases a <;> contradiction)
      right_inv := fun i ↦ by fin_cases i <;> decide }
  have hsumK : (∑ S : NonemptySubset 2, K_sub S) = K_sub S₀ + K_sub S₁ + K_sub S₀₁ := by
    rw [Fintype.sum_equiv e_sub _ (fun i ↦ K_sub (![S₀, S₁, S₀₁] i))
      (fun S ↦ congrArg K_sub (e_sub.left_inv S).symm), Fin.sum_univ_three]
    simp [add_assoc]
  have hsumB : (∑ σr : Bool, Real.exp (freeBoundaryEnergy K_free (fun _ ↦ true) σr)) =
      Real.exp xpp + Real.exp (-xpp) := by
    rw [Fintype.sum_bool]
    simp only [freeBoundaryEnergy_fin2_eq, isingSpin_true, isingSpin_false, mul_one, mul_neg]; rfl
  rw [← hsumK, hsumB]

/-- Thermodynamic-limit free energy theorem for the 2D checkerboard-triangular model. -/
theorem tendsto_freeEnergy_chess (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (K_free : Finset (Fin 2) → ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ 2 ω
            (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))))
      atTop (𝓝 (Real.log (disorderLambdaMax ω W K_free))) :=
  tendsto_freeEnergy_simplex (by omega) _ _ hW₀ hW₁ K_free

/-! #### 2.1 Paired-Interaction 2D Model (``) -/

lemma isEvenFreeCoupling_chessPaired (K₀₂ K₁₂ : ℝ) :
    IsEvenFreeCoupling (chessFreeCoupling 0 K₀₂ K₁₂ 0) := by
  rw [IsEvenFreeCoupling_def]
  intro T heven
  by_cases h0 : T = ∅
  · simp [h0]
  · have hcard : T.card = 2 := by
      have hle : T.card ≤ 2 := by simpa using Finset.card_le_univ T
      have hne0 : T.card ≠ 0 := fun h ↦ h0 (Finset.card_eq_zero.mp h)
      obtain ⟨k, hk⟩ := heven; omega
    have hT : T = {0, 1} :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard]; decide)
    simp [hT]

/-- Odd couplings $K_{\omega^0} = K_{\omega^1} = 0$ in the paired 2D checkerboard-triangular
model (``). -/
theorem chess_paired_odd_eq_zero (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    (W₀ K₀₂ K₁₂ : ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₀
    let K_free := chessFreeCoupling 0 K₀₂ K₁₂ 0
    disorderDerivedCoupling ω W K_free ⟨{0}, Finset.singleton_nonempty 0⟩ = 0 ∧
      disorderDerivedCoupling ω W K_free ⟨{1}, Finset.singleton_nonempty 1⟩ = 0 :=
  ⟨disorderDerivedCoupling_simplex_even_odd_eq_zero (by omega) _ _ W₀
      (isEvenFreeCoupling_chessPaired K₀₂ K₁₂) (by decide),
    disorderDerivedCoupling_simplex_even_odd_eq_zero (by omega) _ _ W₀
      (isEvenFreeCoupling_chessPaired K₀₂ K₁₂) (by decide)⟩

/-- Closed-form solution for $K_{\omega^0 \omega^1}$ (``) and
$\lambda_{\max}$ in the paired-interaction 2D checkerboard-triangular model. -/
theorem chess_paired_K01_eq (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {W₀ : ℝ} (hW₀ : 0 < W₀) (K₀₂ K₁₂ : ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₀
    let K_free := chessFreeCoupling 0 K₀₂ K₁₂ 0
    let S₀₁ : NonemptySubset 2 := ⟨{0, 1}, ⟨0, by simp⟩⟩
    disorderDerivedCoupling ω W K_free S₀₁ =
      (1 / 2 : ℝ) * Real.log (Real.cosh (-K₀₂ + K₁₂) / Real.cosh (K₀₂ + K₁₂)) ∧
      disorderLambdaMax ω W K_free =
        2 * Real.exp (disorderDerivedCoupling ω W K_free S₀₁) * Real.cosh (K₀₂ + K₁₂) := by
  intro ω W K_free S₀₁
  have hK := disorderDerivedCoupling_simplex_even_eq (by omega) ![L₁, L₂]
    (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ (isEvenFreeCoupling_chessPaired K₀₂ K₁₂)
    (S := S₀₁) (by decide)
  have hrhs : rhsVec ω W K_free ![false, true] =
      Real.log (Real.cosh (-K₀₂ + K₁₂) / Real.cosh (K₀₂ + K₁₂)) := by
    rw [rhsVec_simplex2D L₁ L₂ hL₁ hL₂ hW₀ hW₀ K_free false true]
    simp only [K_free, chessFreeCoupling_empty, chessFreeCoupling_zero, chessFreeCoupling_one,
      chessFreeCoupling_univ, isingSpin_false, isingSpin_true]
    have hx : (0 : ℝ) + K₀₂ * -1 + K₁₂ * 1 + 0 * -1 * 1 = -K₀₂ + K₁₂ := by ring
    have hxpp : (0 : ℝ) + K₀₂ + K₁₂ + 0 = K₀₂ + K₁₂ := by ring
    rw [hx, hxpp]
    simp only [ite_self, add_sub_cancel_right]
    have hc1 : Real.exp (-K₀₂ + K₁₂) + Real.exp (-(-K₀₂ + K₁₂)) = 2 * Real.cosh (-K₀₂ + K₁₂) := by
      rw [Real.cosh_eq]; ring
    have hc2 : Real.exp (K₀₂ + K₁₂) + Real.exp (-(K₀₂ + K₁₂)) = 2 * Real.cosh (K₀₂ + K₁₂) := by
      rw [Real.cosh_eq]; ring
    rw [hc1, hc2, ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  have hsum_tau :
      (∑ τ : Fin (2 - 1) → Bool,
          let στ : Fin 2 → Bool := fun i ↦ if h : i.1 < 2 - 1 then τ ⟨i.1, h⟩ else true
          isingSpinProd S₀₁.1 στ * rhsVec ω W K_free στ) =
        -(rhsVec ω W K_free ![false, true]) := by
    let e1 : Bool ≃ (Fin (2 - 1) → Bool) :=
      ⟨fun b _ ↦ b, fun τ ↦ τ ⟨0, by decide⟩, fun _ ↦ rfl, fun τ ↦ by ext i; fin_cases i; rfl⟩
    rw [← Fintype.sum_equiv e1 _ _ (fun _ ↦ rfl), Fintype.sum_bool]
    have htrue : (fun i : Fin 2 ↦ if h : i.1 < 2 - 1 then e1 true ⟨i.1, h⟩ else true) =
        fun _ ↦ true := by ext i; fin_cases i <;> rfl
    have hfalse : (fun i : Fin 2 ↦ if h : i.1 < 2 - 1 then e1 false ⟨i.1, h⟩ else true) =
        ![false, true] := by ext i; fin_cases i <;> rfl
    dsimp only
    rw [htrue, hfalse, rhsVec_all_true, mul_zero, zero_add]
    simp [S₀₁, isingSpinProd_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  change disorderDerivedCoupling ω W K_free S₀₁ = _ at hK
  rw [hsum_tau, hrhs] at hK
  have hK01 : disorderDerivedCoupling ω W K_free S₀₁ =
      (1 / 2 : ℝ) * Real.log (Real.cosh (-K₀₂ + K₁₂) / Real.cosh (K₀₂ + K₁₂)) := by
    rw [hK]; simp; ring
  have hodd := chess_paired_odd_eq_zero L₁ L₂ hL₁ hL₂ W₀ K₀₂ K₁₂
  have hlam := chess_lambdaMax_eq L₁ L₂ hL₁ hL₂ hW₀.ne' W₀ K_free
  dsimp only at hodd hlam
  rw [hodd.1, hodd.2, zero_add, zero_add] at hlam
  have hxpp : K_free ∅ + K_free {0} + K_free {1} + K_free {0, 1} = K₀₂ + K₁₂ := by
    simp [K_free]
  have hcosh : Real.exp (K₀₂ + K₁₂) + Real.exp (-(K₀₂ + K₁₂)) = 2 * Real.cosh (K₀₂ + K₁₂) := by
    rw [Real.cosh_eq]; ring
  rw [hxpp, hcosh] at hlam
  exact ⟨hK01, by rw [hlam]; ring⟩

/-- Free-energy thermodynamic limit for the paired-interaction 2D model. -/
theorem tendsto_freeEnergy_chess_paired (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {W₀ : ℝ} (hW₀ : 0 < W₀) (K₀₂ K₁₂ : ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₀
    let K_free := chessFreeCoupling 0 K₀₂ K₁₂ 0
    let K₀₁ := (1 / 2 : ℝ) * Real.log (Real.cosh (-K₀₂ + K₁₂) / Real.cosh (K₀₂ + K₁₂))
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ 2 ω
            (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))))
      atTop (𝓝 (Real.log (2 * Real.exp K₀₁ * Real.cosh (K₀₂ + K₁₂)))) := by
  intro ω W K_free K₀₁
  have h := tendsto_freeEnergy_chess L₁ L₂ hL₁ hL₂ hW₀ hW₀ K_free
  have hp := chess_paired_K01_eq L₁ L₂ hL₁ hL₂ hW₀ K₀₂ K₁₂
  dsimp only at h hp
  rwa [hp.2, hp.1] at h

end CheckerboardTriangular

/-! ### 3. 3D Simplex Model (``) -/

section Simplex3D

/-- 3D simplex support $\mathcal{S}_3 = \{\omega^0, \omega^1, \omega^2, \omega^3\}$ with
$\omega^0 = 0, \omega^1 = 1, \omega^2 = L_1, \omega^3 = L_1 L_2$ (``). -/
abbrev simplex3DSupport (L₁ L₂ L₃ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (hL₃ : 2 ≤ L₃) :
    Support 3 :=
  simplexSupport ![L₁, L₂, L₃] (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_two.mpr ⟨hL₂, hL₃⟩⟩)

lemma simplex3DSupport_iMax (L₁ L₂ L₃ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (hL₃ : 2 ≤ L₃) :
    (simplex3DSupport L₁ L₂ L₃ hL₁ hL₂ hL₃).iMax = L₁ * L₂ := by
  simp only [simplex3DSupport, simplexSupport_iMax, Nat.zero_lt_succ, ↓reduceDIte,
    latticeStride_def]
  have hf : (univ.filter fun j : Fin 3 ↦ j < ⟨3 - 1, by decide⟩) = {0, 1} := by decide
  rw [hf, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]; rfl

/-- Reduced eigenvector profile
$w_{(\sigma_0, \sigma_1, \sigma_2)} = W_0 (\sigma_0 + 1) / 2 + W_1 (1 - \sigma_0) / 2$
for the 3D simplex (``). -/
theorem reducedProfileVec_simplex3D_eq_formula (L₁ L₂ L₃ : ℕ)
    (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (hL₃ : 2 ≤ L₃)
    (W₀ W₁ : ℝ) (σ : Fin 3 → Bool) :
    reducedProfileVec (simplex3DSupport L₁ L₂ L₃ hL₁ hL₂ hL₃)
        (simplexProfile (by omega) ![L₁, L₂, L₃]
          (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_two.mpr ⟨hL₂, hL₃⟩⟩) W₀ W₁) σ =
      W₀ * (isingSpin (σ 0) + 1) / 2 + W₁ * (1 - isingSpin (σ 0)) / 2 := by
  rw [reducedProfileVec_simplex]
  change (if σ 0 then W₀ else W₁) = _
  cases σ 0 <;> simp <;> ring

private def fin3TripleEquiv : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun σ := (σ 0, σ 1, σ 2)
  left_inv _ := rfl
  right_inv σ := by ext i; fin_cases i <;> rfl

private def finsetFin3Equiv : Bool × Bool × Bool ≃ Finset (Fin 3) where
  toFun
    | (false, false, false) => ∅
    | (true, false, false) => {0}
    | (false, true, false) => {1}
    | (false, false, true) => {2}
    | (true, true, false) => {0, 1}
    | (true, false, true) => {0, 2}
    | (false, true, true) => {1, 2}
    | (true, true, true) => {0, 1, 2}
  invFun T := (decide ((0 : Fin 3) ∈ T), decide ((1 : Fin 3) ∈ T), decide ((2 : Fin 3) ∈ T))
  left_inv p := by rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide
  right_inv T := by
    ext i; fin_cases i <;> by_cases h0 : (0 : Fin 3) ∈ T <;>
      by_cases h1 : (1 : Fin 3) ∈ T <;> by_cases h2 : (2 : Fin 3) ∈ T <;> simp [h0, h1, h2]

private lemma freeBoundaryEnergy_fin3_eq (K_free : Finset (Fin 3) → ℝ)
    (σ : Fin 3 → Bool) (σ₃ : Bool) :
    freeBoundaryEnergy K_free σ σ₃ =
      (K_free ∅ + K_free {0} * isingSpin (σ 0) + K_free {1} * isingSpin (σ 1) +
        K_free {2} * isingSpin (σ 2) +
        K_free {0, 1} * isingSpin (σ 0) * isingSpin (σ 1) +
        K_free {0, 2} * isingSpin (σ 0) * isingSpin (σ 2) +
        K_free {1, 2} * isingSpin (σ 1) * isingSpin (σ 2) +
        K_free {0, 1, 2} * isingSpin (σ 0) * isingSpin (σ 1) * isingSpin (σ 2)) *
        isingSpin σ₃ := by
  rw [freeBoundaryEnergy_def, ← Fintype.sum_equiv finsetFin3Equiv _ _ (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [finsetFin3Equiv, Equiv.coe_fn_mk, isingSpinProd_def, Finset.prod_empty,
    Finset.prod_singleton,
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))]
  ring

/-- Right-hand side $A_{(\sigma_0, \sigma_1, \sigma_2)}$ (``) for
the 3D simplex model. -/
theorem rhsVec_simplex3D (L₁ L₂ L₃ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (hL₃ : 2 ≤ L₃)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (K_free : Finset (Fin 3) → ℝ)
    (s₀ s₁ s₂ : Bool) :
    let x := K_free ∅ + K_free {0} * isingSpin s₀ + K_free {1} * isingSpin s₁ +
      K_free {2} * isingSpin s₂ +
      K_free {0, 1} * isingSpin s₀ * isingSpin s₁ +
      K_free {0, 2} * isingSpin s₀ * isingSpin s₂ +
      K_free {1, 2} * isingSpin s₁ * isingSpin s₂ +
      K_free {0, 1, 2} * isingSpin s₀ * isingSpin s₁ * isingSpin s₂
    let xppp := K_free ∅ + K_free {0} + K_free {1} + K_free {2} +
      K_free {0, 1} + K_free {0, 2} + K_free {1, 2} + K_free {0, 1, 2}
    rhsVec (simplex3DSupport L₁ L₂ L₃ hL₁ hL₂ hL₃)
        (simplexProfile (by omega) ![L₁, L₂, L₃]
          (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_two.mpr ⟨hL₂, hL₃⟩⟩) W₀ W₁)
        K_free ![s₀, s₁, s₂] =
      Real.log (Real.exp x + Real.exp (-x)) - Real.log (Real.exp xppp + Real.exp (-xppp)) +
        Real.log (if s₁ then W₀ else W₁) - Real.log (if s₀ then W₀ else W₁) := by
  dsimp only
  rw [rhsVec_simplex (by omega) _ _ hW₀ hW₁]
  simp only [Fintype.sum_bool, freeBoundaryEnergy_fin3_eq, isingSpin_true, isingSpin_false,
    mul_one, mul_neg, Matrix.cons_val]
  rfl

/-- Explicit 8-equation reduced eigenvalue system (``). -/
theorem simplex3D_reduced_eigen_eq (L₁ L₂ L₃ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (hL₃ : 2 ≤ L₃)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (K_free : Finset (Fin 3) → ℝ)
    (p : Fin (simplex3DSupport L₁ L₂ L₃ hL₁ hL₂ hL₃).iMax → Bool) :
    let ω := simplex3DSupport L₁ L₂ L₃ hL₁ hL₂ hL₃
    let W := simplexProfile (by omega) ![L₁, L₂, L₃]
      (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_two.mpr ⟨hL₂, hL₃⟩⟩) W₀ W₁
    let K := combinedCoupling K_free (disorderDerivedCoupling ω W K_free)
    (transferMatrix ω K *ᵥ liftedEigenvector ω W) p =
      disorderLambdaMax ω W K_free *
        (if p ⟨0, ω.iMax_pos_of_one_le (by decide)⟩ then W₀ else W₁) := by
  intro ω W K
  have h := congrFun (transferMatrix_mulVec_liftedEigenvector (by omega) ω
    (simplexProfile_pos (by omega) _ _ hW₀ hW₁) K_free) p
  rw [h, Pi.smul_apply, smul_eq_mul, liftedEigenvector_def, simplexProfile_def]
  congr 2

private lemma disorderDerivedCoupling_simplex3D_expand (L₁ L₂ L₃ : ℕ)
    (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (hL₃ : 2 ≤ L₃)
    (W₀ W₁ : ℝ) (K_free : Finset (Fin 3) → ℝ) (S : NonemptySubset 3) :
    let ω := simplex3DSupport L₁ L₂ L₃ hL₁ hL₂ hL₃
    let W := simplexProfile (by omega) ![L₁, L₂, L₃]
      (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_two.mpr ⟨hL₂, hL₃⟩⟩) W₀ W₁
    disorderDerivedCoupling ω W K_free S =
      -(isingSpinProd S.1 ![false, true, true] * rhsVec ω W K_free ![false, true, true] +
        isingSpinProd S.1 ![true, false, true] * rhsVec ω W K_free ![true, false, true] +
        isingSpinProd S.1 ![false, false, true] * rhsVec ω W K_free ![false, false, true] +
        isingSpinProd S.1 ![true, true, false] * rhsVec ω W K_free ![true, true, false] +
        isingSpinProd S.1 ![false, true, false] * rhsVec ω W K_free ![false, true, false] +
        isingSpinProd S.1 ![true, false, false] * rhsVec ω W K_free ![true, false, false] +
        isingSpinProd S.1 ![false, false, false] * rhsVec ω W K_free ![false, false, false]) /
        8 := by
  intro ω W
  rw [disorderDerivedCoupling_def, sum_nonAllTrue_mul_rhsVec_eq,
    ← Fintype.sum_equiv fin3TripleEquiv _ _ (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue : fin3TripleEquiv (true, true, true) = fun _ : Fin 3 ↦ true := by
    ext i; fin_cases i <;> rfl
  have hppp : rhsVec ω W K_free (fin3TripleEquiv (true, true, true)) = 0 := by
    rw [htrue, rhsVec_all_true]
  have h110 : fin3TripleEquiv (true, true, false) = ![true, true, false] := rfl
  have h101 : fin3TripleEquiv (true, false, true) = ![true, false, true] := rfl
  have h100 : fin3TripleEquiv (true, false, false) = ![true, false, false] := rfl
  have h011 : fin3TripleEquiv (false, true, true) = ![false, true, true] := rfl
  have h010 : fin3TripleEquiv (false, true, false) = ![false, true, false] := rfl
  have h001 : fin3TripleEquiv (false, false, true) = ![false, false, true] := rfl
  have h000 : fin3TripleEquiv (false, false, false) = ![false, false, false] := rfl
  rw [hppp, h110, h101, h100, h011, h010, h001, h000, mul_zero, zero_add]
  norm_num; ring

/-- Explicit 7-coupling formulas for the 3D simplex (``). -/
theorem simplex3D_K_eq (L₁ L₂ L₃ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (hL₃ : 2 ≤ L₃)
    (W₀ W₁ : ℝ) (K_free : Finset (Fin 3) → ℝ) :
    let ω := simplex3DSupport L₁ L₂ L₃ hL₁ hL₂ hL₃
    let W := simplexProfile (by omega) ![L₁, L₂, L₃]
      (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_two.mpr ⟨hL₂, hL₃⟩⟩) W₀ W₁
    let K_sub := disorderDerivedCoupling ω W K_free
    let A_mpp := rhsVec ω W K_free ![false, true, true]
    let A_pmp := rhsVec ω W K_free ![true, false, true]
    let A_mmp := rhsVec ω W K_free ![false, false, true]
    let A_ppm := rhsVec ω W K_free ![true, true, false]
    let A_mpm := rhsVec ω W K_free ![false, true, false]
    let A_pmm := rhsVec ω W K_free ![true, false, false]
    let A_mmm := rhsVec ω W K_free ![false, false, false]
    K_sub ⟨{0}, Finset.singleton_nonempty 0⟩ =
      -(1 / 8 : ℝ) * (-A_mpp + A_pmp - A_mmp + A_ppm - A_mpm + A_pmm - A_mmm) ∧
    K_sub ⟨{1}, Finset.singleton_nonempty 1⟩ =
      -(1 / 8 : ℝ) * (A_mpp - A_pmp - A_mmp + A_ppm + A_mpm - A_pmm - A_mmm) ∧
    K_sub ⟨{2}, Finset.singleton_nonempty 2⟩ =
      -(1 / 8 : ℝ) * (A_mpp + A_pmp + A_mmp - A_ppm - A_mpm - A_pmm - A_mmm) ∧
    K_sub ⟨{0, 1}, ⟨0, by simp⟩⟩ =
      -(1 / 8 : ℝ) * (-A_mpp - A_pmp + A_mmp + A_ppm - A_mpm - A_pmm + A_mmm) ∧
    K_sub ⟨{0, 2}, ⟨0, by simp⟩⟩ =
      -(1 / 8 : ℝ) * (-A_mpp + A_pmp - A_mmp - A_ppm + A_mpm - A_pmm + A_mmm) ∧
    K_sub ⟨{1, 2}, ⟨1, by simp⟩⟩ =
      -(1 / 8 : ℝ) * (A_mpp - A_pmp - A_mmp - A_ppm - A_mpm + A_pmm + A_mmm) ∧
    K_sub ⟨{0, 1, 2}, ⟨0, by simp⟩⟩ =
      -(1 / 8 : ℝ) * (-A_mpp - A_pmp + A_mmp - A_ppm + A_mpm + A_pmm - A_mmm) := by
  intro ω W K_sub A_mpp A_pmp A_mmp A_ppm A_mpm A_pmm A_mmm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [K_sub] <;>
    rw [disorderDerivedCoupling_simplex3D_expand]
  · simp; ring
  · simp; ring
  · simp; ring
  · simp only [isingSpinProd_def, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Matrix.cons_val, isingSpin_false, isingSpin_true]
    ring
  · simp only [isingSpinProd_def, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Matrix.cons_val, isingSpin_false, isingSpin_true]
    ring
  · simp only [isingSpinProd_def, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Matrix.cons_val, isingSpin_false, isingSpin_true]
    ring
  · simp only [isingSpinProd_def,
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Matrix.cons_val, isingSpin_false, isingSpin_true]
    ring

/-- Free-energy thermodynamic limit for the 3D simplex model. -/
theorem tendsto_freeEnergy_simplex3D (L₁ L₂ L₃ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (hL₃ : 2 ≤ L₃)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (K_free : Finset (Fin 3) → ℝ) :
    let ω := simplex3DSupport L₁ L₂ L₃ hL₁ hL₂ hL₃
    let W := simplexProfile (by omega) ![L₁, L₂, L₃]
      (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_two.mpr ⟨hL₂, hL₃⟩⟩) W₀ W₁
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ 3 ω
            (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))))
      atTop (𝓝 (Real.log (disorderLambdaMax ω W K_free))) :=
  tendsto_freeEnergy_simplex (by omega) _ _ hW₀ hW₁ K_free

/-- Even-spin vanishing of odd couplings (`K_0 = K_1 = K_2 = K_{012} = 0`) and halved 3-term
pair formulas for the 3D simplex (``). -/
theorem simplex3D_even_K_eq (L₁ L₂ L₃ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (hL₃ : 2 ≤ L₃)
    (W₀ : ℝ) {K_free : Finset (Fin 3) → ℝ} (hK_free : IsEvenFreeCoupling K_free) :
    let ω := simplex3DSupport L₁ L₂ L₃ hL₁ hL₂ hL₃
    let W := simplexProfile (by omega) ![L₁, L₂, L₃]
      (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_two.mpr ⟨hL₂, hL₃⟩⟩) W₀ W₀
    let K_sub := disorderDerivedCoupling ω W K_free
    let A_mpp := rhsVec ω W K_free ![false, true, true]
    let A_pmp := rhsVec ω W K_free ![true, false, true]
    let A_mmp := rhsVec ω W K_free ![false, false, true]
    K_sub ⟨{0}, Finset.singleton_nonempty 0⟩ = 0 ∧
      K_sub ⟨{1}, Finset.singleton_nonempty 1⟩ = 0 ∧
      K_sub ⟨{2}, Finset.singleton_nonempty 2⟩ = 0 ∧
      K_sub ⟨{0, 1, 2}, ⟨0, by simp⟩⟩ = 0 ∧
      K_sub ⟨{0, 1}, ⟨0, by simp⟩⟩ = -(1 / 4 : ℝ) * (-A_mpp - A_pmp + A_mmp) ∧
      K_sub ⟨{0, 2}, ⟨0, by simp⟩⟩ = -(1 / 4 : ℝ) * (-A_mpp + A_pmp - A_mmp) ∧
      K_sub ⟨{1, 2}, ⟨1, by simp⟩⟩ = -(1 / 4 : ℝ) * (A_mpp - A_pmp - A_mmp) := by
  intro ω W K_sub A_mpp A_pmp A_mmp
  have heven_expand : ∀ S : NonemptySubset 3, Even S.1.card →
      K_sub S = -(isingSpinProd S.1 ![false, true, true] * A_mpp +
        isingSpinProd S.1 ![true, false, true] * A_pmp +
        isingSpinProd S.1 ![false, false, true] * A_mmp) / 4 := by
    intro S heven
    dsimp [K_sub]
    rw [disorderDerivedCoupling_simplex_even_eq (by omega) _ _ W₀ hK_free heven,
      ← Fintype.sum_equiv fin2PairEquiv _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have h1 : (fun i : Fin 3 ↦ if h : i.1 < 3 - 1 then fin2PairEquiv (true, true) ⟨i.1, h⟩
        else true) = fun _ ↦ true := by ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 3 ↦ if h : i.1 < 3 - 1 then fin2PairEquiv (false, true) ⟨i.1, h⟩
        else true) = ![false, true, true] := by ext i; fin_cases i <;> rfl
    have h3 : (fun i : Fin 3 ↦ if h : i.1 < 3 - 1 then fin2PairEquiv (true, false) ⟨i.1, h⟩
        else true) = ![true, false, true] := by ext i; fin_cases i <;> rfl
    have h4 : (fun i : Fin 3 ↦ if h : i.1 < 3 - 1 then fin2PairEquiv (false, false) ⟨i.1, h⟩
        else true) = ![false, false, true] := by ext i; fin_cases i <;> rfl
    change -(isingSpinProd S.1 _ * rhsVec ω W K_free _ +
        isingSpinProd S.1 _ * rhsVec ω W K_free _ +
        (isingSpinProd S.1 _ * rhsVec ω W K_free _ +
          isingSpinProd S.1 _ * rhsVec ω W K_free _)) / (2 : ℝ) ^ (3 - 1) = _
    rw [h1, h2, h3, h4, rhsVec_all_true, mul_zero, zero_add]; norm_num; ring
  refine ⟨
    disorderDerivedCoupling_simplex_even_odd_eq_zero (by omega) _ _ W₀ hK_free (by decide),
    disorderDerivedCoupling_simplex_even_odd_eq_zero (by omega) _ _ W₀ hK_free (by decide),
    disorderDerivedCoupling_simplex_even_odd_eq_zero (by omega) _ _ W₀ hK_free (by decide),
    disorderDerivedCoupling_simplex_even_odd_eq_zero (by omega) _ _ W₀ hK_free (by decide),
    ?_, ?_, ?_⟩
  · rw [heven_expand _ (by decide)]
    simp only [isingSpinProd_def, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Matrix.cons_val, isingSpin_false, isingSpin_true]
    ring
  · rw [heven_expand _ (by decide)]
    simp only [isingSpinProd_def, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Matrix.cons_val, isingSpin_false, isingSpin_true]
    ring
  · rw [heven_expand _ (by decide)]
    simp only [isingSpinProd_def, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Matrix.cons_val, isingSpin_false, isingSpin_true]
    ring

/-- Simplified even-spin `rhsVec` for the 3D simplex (``). -/
theorem rhsVec_simplex3D_even (L₁ L₂ L₃ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (hL₃ : 2 ≤ L₃)
    {W₀ : ℝ} (hW₀ : 0 < W₀) {K_free : Finset (Fin 3) → ℝ}
    (hK_free : IsEvenFreeCoupling K_free) (s₀ s₁ s₂ : Bool) :
    let x := K_free {0} * isingSpin s₀ + K_free {1} * isingSpin s₁ +
      K_free {2} * isingSpin s₂ +
      K_free {0, 1, 2} * isingSpin s₀ * isingSpin s₁ * isingSpin s₂
    let xppp := K_free {0} + K_free {1} + K_free {2} + K_free {0, 1, 2}
    rhsVec (simplex3DSupport L₁ L₂ L₃ hL₁ hL₂ hL₃)
        (simplexProfile (by omega) ![L₁, L₂, L₃]
          (Fin.forall_fin_succ.mpr ⟨hL₁, Fin.forall_fin_two.mpr ⟨hL₂, hL₃⟩⟩) W₀ W₀)
        K_free ![s₀, s₁, s₂] =
      Real.log (Real.exp x + Real.exp (-x)) - Real.log (Real.exp xppp + Real.exp (-xppp)) := by
  dsimp only
  rw [rhsVec_simplex3D L₁ L₂ L₃ hL₁ hL₂ hL₃ hW₀ hW₀ K_free s₀ s₁ s₂]
  rw [IsEvenFreeCoupling_def] at hK_free
  have h0 : K_free ∅ = 0 := hK_free ∅ (by decide)
  have h01 : K_free {0, 1} = 0 := hK_free {0, 1} (by decide)
  have h02 : K_free {0, 2} = 0 := hK_free {0, 2} (by decide)
  have h12 : K_free {1, 2} = 0 := hK_free {1, 2} (by decide)
  simp only [h0, h01, h02, h12, zero_add, zero_mul, add_zero, ite_self]
  ring

end Simplex3D

end Papers.arxiv_2103_08425

end
