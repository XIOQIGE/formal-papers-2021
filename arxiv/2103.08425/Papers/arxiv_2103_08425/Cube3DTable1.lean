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

public import Papers.arxiv_2103_08425.Cube3DModels

/-!
# Section 4.3 General 3D Cube Numerical Example and Table 1 (``)

This module formalizes the Section 4.3 numerical example (``, Table 1
``, and ``) of `arXiv:2103.08425v1` under standard Lean axioms:
1. Binary row indexing `table1RowIdx` / `table1RowEquiv : Finset (Fin 7) ≃ Fin 128`, nonempty
   subset decoding `table1Subset`, and 7-spin encoding `spin7Equiv : (Fin 7 → Bool) ≃ Fin 128`.
2. The 16 eigenvector weights `table1Weights` ($W_i = i + 1$), the 128 free boundary couplings
   `table1KFree`, and the 127 tabulated derived couplings `table1KTable`.
3. Rigorous `decide`-certified kernel verification of all 128 `freeBoundaryEnergy` values, all 128
   Boltzmann log-sums, all 16 `Real.log (W i)` values, and all 127 Walsh--Hadamard derived
   couplings to within `≤ 1 / 10 ^ 12` (`table1_derivedCouplings_eq`,
   `table1_all_derivedCouplings_via_finset`).
4. Exact Walsh--Hadamard sum reduction (`sum_nonemptySubset_disorderDerivedCoupling_eq`),
   certified numerical bounds `|lam - 201.511609971965| < 1 / 10 ^ 10` and
   `|Real.log lam - 5.305846997454| < 1 / 10 ^ 10` (`table1_lambdaMax_and_freeEnergy`), and the
   fixed-cross-section and growing-lattice thermodynamic-limit theorems
   (`table1_tendsto_freeEnergy`, `table1_tendsto_freeEnergy_growingLattice`).

## Main declarations

- `Papers.arxiv_2103_08425.table1RowIdx`, `Papers.arxiv_2103_08425.table1RowEquiv`,
  `Papers.arxiv_2103_08425.table1Subset`, `Papers.arxiv_2103_08425.spin7ToFin`,
  `Papers.arxiv_2103_08425.finToSpin7`, `Papers.arxiv_2103_08425.spin7Equiv`.
- `Papers.arxiv_2103_08425.table1Weights`, `Papers.arxiv_2103_08425.table1KFree`,
  `Papers.arxiv_2103_08425.table1KTable`.
- `Papers.arxiv_2103_08425.table1_derivedCouplings_eq`,
  `Papers.arxiv_2103_08425.table1_all_derivedCouplings_via_finset`.
- `Papers.arxiv_2103_08425.sum_nonemptySubset_disorderDerivedCoupling_eq`,
  `Papers.arxiv_2103_08425.table1_lambdaMax_and_freeEnergy`,
  `Papers.arxiv_2103_08425.table1_tendsto_freeEnergy`,
  `Papers.arxiv_2103_08425.table1_tendsto_freeEnergy_growingLattice`.

## Source correspondence

In `main.tex` (`arXiv:2103.08425v1`):
- ``, ``: `table1Weights`, `table1KFree`, `table1KTable`,
  `table1_derivedCouplings_eq`, `table1_all_derivedCouplings_via_finset`.
- ``: `table1_lambdaMax_and_freeEnergy`, `table1_tendsto_freeEnergy`,
  `table1_tendsto_freeEnergy_growingLattice`.

## Formalization Notes

None. All 127 derived couplings in Table 1 (``) and both numerical values in
`` are verified within the stated tolerances.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset Filter ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Binary encodings for Table 1 subsets and 7-spin configurations -/

section Encodings

private lemma sum_range_bit_pow2 (n k : ℕ) :
    ∑ j ∈ Finset.range k, (if (n / 2 ^ j) % 2 = 1 then 2 ^ j else 0) = n % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h]

/-- Table 1 row index $\sum_{i \in S} 2^{6 - i} \in \mathrm{Fin}\,128$, mapping
$\varnothing \mapsto 0$, $\{6\} \mapsto 1$, $\dots$, $\{0,1,2,3,4,5,6\} \mapsto 127$. -/
def table1RowIdx (S : Finset (Fin 7)) : Fin 128 :=
  ⟨∑ i ∈ S, 2 ^ (6 - i.1), by
    have hle : ∑ i ∈ S, 2 ^ (6 - i.1) ≤ ∑ i : Fin 7, 2 ^ (6 - i.1) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have h127 : ∑ i : Fin 7, 2 ^ (6 - i.1) = 127 := by decide
    omega⟩

lemma table1RowIdx_def (S : Finset (Fin 7)) :
    (table1RowIdx S).1 = ∑ i ∈ S, 2 ^ (6 - i.1) := by rw [table1RowIdx]

lemma table1RowIdx_empty : table1RowIdx ∅ = 0 := by
  ext; simp [table1RowIdx_def]

/-- Subset of $\mathrm{Fin}\,7$ decoded from a Table 1 row index. -/
def table1BitFinset (idx : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter fun i : Fin 7 ↦ (idx / 2 ^ (6 - i.1)) % 2 = 1

lemma table1BitFinset_def (idx : ℕ) :
    table1BitFinset idx = Finset.univ.filter fun i : Fin 7 ↦ (idx / 2 ^ (6 - i.1)) % 2 = 1 := by
  rw [table1BitFinset]

@[simp]
lemma mem_table1BitFinset (idx : ℕ) (i : Fin 7) :
    i ∈ table1BitFinset idx ↔ (idx / 2 ^ (6 - i.1)) % 2 = 1 := by
  simp [table1BitFinset_def]

private def revFin7 : Fin 7 ≃ Fin 7 where
  toFun i := ⟨6 - i.1, by omega⟩
  invFun i := ⟨6 - i.1, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

private def table1BoolEquiv : Finset (Fin 7) ≃ (Fin 7 → Bool) where
  toFun S j := decide (revFin7 j ∉ S)
  invFun s := Finset.univ.filter fun i : Fin 7 ↦ !(s (revFin7 i))
  left_inv S := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true',
      decide_eq_false_iff_not, not_not]
    have hrev : revFin7 (revFin7 i) = i := revFin7.left_inv i
    rw [hrev]
  right_inv s := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true']
    have hrev : revFin7 (revFin7 j) = j := revFin7.left_inv j
    rw [hrev]; cases s j <;> rfl

private lemma table1RowIdx_eq_spinTuple (S : Finset (Fin 7)) :
    table1RowIdx S = spinTupleToFinIdx 7 (table1BoolEquiv S) := by
  ext
  rw [table1RowIdx_def, spinTupleToFinIdx_apply]
  rw [← Equiv.sum_comp revFin7 (fun j ↦ (if table1BoolEquiv S j then 0 else 1) * 2 ^ j.1)]
  have hcongr : (∑ i : Fin 7,
      (if table1BoolEquiv S (revFin7 i) then 0 else 1) * 2 ^ (revFin7 i).1) =
      ∑ i : Fin 7, if i ∈ S then 2 ^ (6 - i.1) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrev : revFin7 (revFin7 i) = i := revFin7.left_inv i
    change (if decide (revFin7 (revFin7 i) ∉ S) then 0 else 1) * 2 ^ (6 - i.1) = _
    rw [hrev]
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma table1RowIdx_table1BitFinset (idx : Fin 128) :
    table1RowIdx (table1BitFinset idx.1) = idx := by
  ext
  rw [table1RowIdx_def, table1BitFinset_def, Finset.sum_filter]
  rw [← Equiv.sum_comp revFin7
    (fun j : Fin 7 ↦ if (idx.1 / 2 ^ (6 - j.1)) % 2 = 1 then 2 ^ (6 - j.1) else 0)]
  have hcongr : (∑ j : Fin 7,
      if (idx.1 / 2 ^ (6 - (revFin7 j).1)) % 2 = 1 then 2 ^ (6 - (revFin7 j).1) else 0) =
      ∑ j : Fin 7, if (idx.1 / 2 ^ j.1) % 2 = 1 then 2 ^ j.1 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : 6 - (revFin7 j).1 = j.1 := by dsimp [revFin7]; omega
    rw [hsub]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun j ↦ if (idx.1 / 2 ^ j) % 2 = 1 then 2 ^ j else 0),
    sum_range_bit_pow2, show (2 ^ 7 : ℕ) = 128 from rfl, Nat.mod_eq_of_lt idx.isLt]

/-- Bijection between subsets $S \subseteq \mathrm{Fin}\,7$ and Table 1 row indices `Fin 128`. -/
def table1RowEquiv : Finset (Fin 7) ≃ Fin 128 where
  toFun := table1RowIdx
  invFun idx := table1BitFinset idx.1
  left_inv S := by
    have hinj : Function.Injective table1RowIdx := by
      intro S₁ S₂ h
      rw [table1RowIdx_eq_spinTuple, table1RowIdx_eq_spinTuple] at h
      exact table1BoolEquiv.injective ((spinTupleToFinIdx 7).injective h)
    exact hinj (table1RowIdx_table1BitFinset (table1RowIdx S))
  right_inv := table1RowIdx_table1BitFinset

lemma table1RowEquiv_apply (S : Finset (Fin 7)) :
    table1RowEquiv S = table1RowIdx S := by rw [table1RowEquiv]; rfl

lemma table1RowEquiv_symm_apply (idx : Fin 128) :
    table1RowEquiv.symm idx = table1BitFinset idx.1 := by rw [table1RowEquiv]; rfl

lemma table1RowIdx_ne_zero_of_nonempty (S : NonemptySubset 7) :
    (table1RowIdx S.1).1 ≠ 0 := by
  intro h
  have h0 : table1RowIdx S.1 = table1RowIdx ∅ := by
    ext; rw [h, table1RowIdx_empty]; rfl
  exact S.2.ne_empty (table1RowEquiv.injective h0)

/-- Nonempty interaction subset decoded from a nonzero Table 1 row index `idx : Fin 128`. -/
def table1Subset (idx : Fin 128) (hidx : idx.1 ≠ 0) : NonemptySubset 7 :=
  ⟨table1BitFinset idx.1, by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hidx
    have h := table1RowIdx_table1BitFinset idx
    rw [he, table1RowIdx_empty] at h
    exact congrArg Fin.val h.symm⟩

lemma table1Subset_def (idx : Fin 128) (hidx : idx.1 ≠ 0) :
    (table1Subset idx hidx).1 = table1BitFinset idx.1 := by rw [table1Subset]

@[simp]
lemma mem_table1Subset_iff (idx : Fin 128) (hidx : idx.1 ≠ 0) (i : Fin 7) :
    i ∈ (table1Subset idx hidx).1 ↔ (idx.1 / 2 ^ (6 - i.1)) % 2 = 1 := by
  rw [table1Subset_def, mem_table1BitFinset]

lemma table1Subset_table1RowIdx (S : NonemptySubset 7) :
    table1Subset (table1RowIdx S.1) (table1RowIdx_ne_zero_of_nonempty S) = S := by
  ext i
  have h := table1RowEquiv.symm_apply_apply S.1
  rw [table1RowEquiv_symm_apply, table1RowEquiv_apply] at h
  rw [table1Subset_def, h]

/-- Encode a 7-spin tuple $\sigma : \mathrm{Fin}\,7 \to \mathrm{Bool}$ as
$\sum_{i=0}^6 \mathbf{1}_{\sigma_i = \mathrm{true}} 2^i \in \mathrm{Fin}\,128$. -/
def spin7ToFin (σ : Fin 7 → Bool) : Fin 128 :=
  ⟨∑ i : Fin 7, (if σ i then 1 else 0) * 2 ^ i.1, by
    have hle : ∑ i : Fin 7, (if σ i then 1 else 0) * 2 ^ i.1 ≤ ∑ i : Fin 7, 2 ^ i.1 :=
      Finset.sum_le_sum fun i _ ↦ by cases σ i <;> simp
    have h127 : ∑ i : Fin 7, 2 ^ i.1 = 127 := by decide
    omega⟩

lemma spin7ToFin_def (σ : Fin 7 → Bool) :
    (spin7ToFin σ).1 = ∑ i : Fin 7, (if σ i then 1 else 0) * 2 ^ i.1 := by rw [spin7ToFin]

/-- Decode `m : Fin 128` into a 7-spin configuration with bit $i$ true iff $\lfloor m/2^i\rfloor$
is odd; in particular `finToSpin7 127 = fun _ ↦ true`. -/
def finToSpin7 (m : Fin 128) : Fin 7 → Bool :=
  fun i ↦ (m.1 / 2 ^ i.1) % 2 = 1

lemma finToSpin7_def (m : Fin 128) (i : Fin 7) :
    finToSpin7 m i = decide ((m.1 / 2 ^ i.1) % 2 = 1) := by rw [finToSpin7]

private lemma spin7ToFin_eq_spinTuple (σ : Fin 7 → Bool) :
    spin7ToFin σ = spinTupleToFinIdx 7 (fun i ↦ !(σ i)) := by
  ext
  rw [spin7ToFin_def, spinTupleToFinIdx_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases σ i <;> simp

private lemma spin7ToFin_finToSpin7 (m : Fin 128) :
    spin7ToFin (finToSpin7 m) = m := by
  ext
  rw [spin7ToFin_def]
  have hcongr : (∑ i : Fin 7, (if finToSpin7 m i then 1 else 0) * 2 ^ i.1) =
      ∑ i : Fin 7, if (m.1 / 2 ^ i.1) % 2 = 1 then 2 ^ i.1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finToSpin7_def]
    by_cases h : (m.1 / 2 ^ i.1) % 2 = 1 <;> simp [h]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun i ↦ if (m.1 / 2 ^ i) % 2 = 1 then 2 ^ i else 0),
    sum_range_bit_pow2, show (2 ^ 7 : ℕ) = 128 from rfl, Nat.mod_eq_of_lt m.isLt]

/-- Bijection between 7-spin tuples $\mathrm{Fin}\,7 \to \mathrm{Bool}$ and `Fin 128`. -/
def spin7Equiv : (Fin 7 → Bool) ≃ Fin 128 where
  toFun := spin7ToFin
  invFun := finToSpin7
  left_inv σ := by
    have hinj : Function.Injective spin7ToFin := by
      intro σ₁ σ₂ h
      rw [spin7ToFin_eq_spinTuple, spin7ToFin_eq_spinTuple] at h
      have h' := (spinTupleToFinIdx 7).injective h
      ext i
      have hi := congrFun h' i
      cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all
    exact hinj (spin7ToFin_finToSpin7 (spin7ToFin σ))
  right_inv := spin7ToFin_finToSpin7

lemma spin7Equiv_apply (σ : Fin 7 → Bool) : spin7Equiv σ = spin7ToFin σ := by
  rw [spin7Equiv]; rfl

lemma spin7Equiv_symm_apply (m : Fin 128) : spin7Equiv.symm m = finToSpin7 m := by
  rw [spin7Equiv]; rfl

lemma finToSpin7_last : finToSpin7 ⟨127, by decide⟩ = fun _ ↦ true := by
  have h : spin7ToFin (fun _ ↦ true) = ⟨127, by decide⟩ := by
    ext; rw [spin7ToFin_def]; decide
  rw [← h]
  exact spin7Equiv.left_inv _

private def nonAllTrueBool7Equiv : NonAllTrueBool 7 ≃ Fin 127 where
  toFun σ := ⟨(spin7ToFin σ.1).1, by
    have hlt := (spin7ToFin σ.1).isLt
    have hne : (spin7ToFin σ.1).1 ≠ 127 := by
      intro heq
      apply σ.2
      have hinv := spin7Equiv.symm_apply_apply σ.1
      rw [spin7Equiv_symm_apply, spin7Equiv_apply] at hinv
      rw [← hinv, show spin7ToFin σ.1 = ⟨127, by decide⟩ from Fin.ext heq, finToSpin7_last]
    omega⟩
  invFun m := ⟨finToSpin7 ⟨m.1, by omega⟩, by
    intro heq
    have h := congrArg spin7ToFin heq
    rw [spin7ToFin_finToSpin7] at h
    have h127 : (spin7ToFin (fun _ ↦ true)).1 = 127 := by rw [spin7ToFin_def]; decide
    have hval := congrArg Fin.val h
    dsimp at hval
    omega⟩
  left_inv σ := Subtype.ext (spin7Equiv.left_inv σ.1)
  right_inv m := Fin.ext (by
    dsimp
    exact congrArg Fin.val (spin7ToFin_finToSpin7 ⟨m.1, by omega⟩))

end Encodings

/-! ### 2. Table 1 data arrays and parameters (``, ``) -/

section Table1Data

private def t1KFreeArr : Array ℤ := #[
  -959, -533, -666, -500, 169, 724, 478, 358, -38, -536, 705, -855, 281, -173, 961, -509, -5,
  942, -173, 436, -609, -396, 902, -847, -708, -618, 421, -284, 718, 895, 447, 726, -229, 538,
  869, 912, 667, -701, 35, 894, -297, 811, 322, -667, 673, -336, 141, 711, -747, -132, 547, 644,
  -338, -243, -963, -141, -277, 741, 529, -222, -684, 35, -810, 842, -712, -894, 40, -58, 264,
  -352, 446, 805, 890, -271, -630, 350, 6, 101, -607, 548, 629, -377, -916, 954, -244, 840, -34,
  376, 931, -692, -56, -561, -374, 323, 537, 538, -882, -918, -71, -459, -167, 115, -361, 658,
  -296, 930, 977, -694, 673, -614, 21, -255, -76, 72, -730, 829, -223, 573, 97, -488, 986, 290,
  161, -364, -645, -233, 655, 574]

private def t1KTabArr : Array ℤ := #[
  0, -379046232278, 142211623068, -379518097153, 418665068038, -15571879954, -191009769175,
  552160328153, 276243393364, 382664591954, 284722589540, -953293690482, 127881283934,
  -546815648493, -160889227814, 208902503053, -403697533293, 215498806729, 448447160140,
  66243725686, -91438717858, 142820253, 37012053881, 33179886870, -309608957576, 190834307340,
  27291467420, -422177722572, 70737925480, 345317928814, 896734626961, 450967179463,
  -252947812800, -111424106275, 245696675844, 446338504569, 215167461642, -357213820067,
  25998977020, 454040219232, 45720414878, -16378972164, 576276729173, -85103136065,
  260333650275, 18402858556, -228737248646, 181295223479, 192227239409, -184582953850,
  -133470739538, 143449561581, -1992414255, -86762892607, 142378206874, -631511160521,
  419819514087, -257286850158, 317340798941, 539226683743, -572254314148, -508124003229,
  83471878534, -512569609229, -304070758119, -174846482917, 32907610556, -179042204018,
  651767718020, -382313874261, -19201981635, 743440233816, 325563068418, -269863102161,
  -459104744937, -133757061751, -224023321885, 130384139367, -362346585020, 925937476851,
  -160817421538, -129635535155, -21187519794, 303671222289, -236235921559, 21138654751,
  -367373554751, -160269836991, 386961845874, -999506904306, -266726413649, -389832355853,
  589685176802, -136503598510, 252986328530, 561101185654, -614494938614, 94186215087,
  -495480319115, 278818413718, -353921515032, -208859237885, 415497288673, 184005076081,
  231884125165, -297705503151, -122743994152, -40893126584, -137055273136, 517721807397,
  247575542266, -408994250272, 143283135, -189772729402, -57641009793, 377304965015,
  -896982823455, 5295252682, -578653391698, -173186217601, 407624202508, -333515770198,
  -307969720110, -10260842557, -47631120149, 149222316210, 726174894060, -105426815869]

private def t1EIntArr : Array ℤ := #[
  3071, -5727, 225, -5809, 5983, -4383, 453, 9875, -957, 5601, 10589, -16665, 4575, 18765,
  -13491, -5465, 7615, -4067, 5729, 1723, -545, -6515, 341, 4863, -4477, 1213, 1165, 2019,
  -15041, 2313, -10739, -557, 7837, -2369, -1669, 11689, 1605, -5193, -3305, -10923, 8737, 3631,
  -737, -3639, -6723, 1771, -7185, 3961, -8671, 2271, -11777, -1143, -9087, -2065, 3075, -12675,
  293, -3233, 4547, 9657, 8905, 5779, 203, -2511, -3077, -7899, -6883, 2099, 6243, 11053, 6433,
  -10393, -5061, -767, 7389, -2737, -289, 805, -5827, 2783, 2819, 417, 6365, -10153, 7195, 2681,
  1585, -6917, 1467, -683, 3397, -2693, 2415, 1017, -3979, -9237, -10083, -11585, -709, -14535,
  -1731, 2127, 12423, -731, -2531, 1259, -4269, -9843, -7135, -14977, 1235, -9107, -2599, -2545,
  6623, 849, -6143, 1719, 2451, -6475, -9375, -7629, 7391, -2147, -4035, -705, 1943, 5813]

private def t1LogSLoArr : Array ℤ := #[
  515473355395959, 849959402570660, 303225715885791, 851705440229467, 806245425501405,
  715566669225964, 302271208850151, 1182091015472653, 365734966047684, 739279131142942,
  1219843791408409, 1922994935746153, 636700728472566, 2055675946922805, 1605594935746226,
  802995624694192, 969444202777905, 683973540762165, 767493278726766, 373497782611829,
  347297427945203, 928758981900246, 302092994439225, 680903809228374, 711611270775953,
  319226970706861, 299995380147482, 367326310907459, 1768005732961529, 412735459711970,
  1330394935764235, 324084061921557, 922329482884365, 485682111226885, 407653265708982,
  1278761228892593, 310557780462170, 767791693691312, 570326252321260, 1332089527288710,
  943014730941699, 432764955619978, 295935152596299, 583630130387200, 902558538239923,
  259935685714784, 938222464115459, 396425877066782, 1115590665959065, 368875062729877,
  1417489527281444, 356824661096919, 1157190665405389, 455525329060374, 418140461596321,
  1507289527280103, 231659716260236, 553589613162575, 454801052959909, 965700003683653,
  959814727264417, 647219497572919, 214845168781000, 470895667937923, 585065064064882,
  1067158879110274, 959105069145520, 407660037719247, 832244910003774, 1313244154218161,
  837891568713514, 1310105020154049, 770007455189856, 349446239452547, 899843890547989,
  530356129638746, 314352093423591, 297957290970874, 839195269755049, 440233572456660,
  490553627692778, 312164020478668, 831091649393054, 1286105020181051, 927444266766366,
  476978082190119, 361709491847602, 962505065921963, 337573837015829, 342582209302195,
  500934691967251, 525970944520315, 422522317732401, 307513582791712, 654408390691798,
  1180194936110798, 1256790665036995, 1406990664981685, 317085923567405, 1693289527279843,
  422630802257377, 355503293334790, 1352161228872750, 319018848808567, 483485086777833,
  229083370308814, 646624634172513, 1204022457764971, 943758521994842, 1727958509299406,
  180103158037584, 1130422457870242, 508574749059709, 503195721922841, 772161876912036,
  246114261618848, 862790818842582, 319731425806815, 357649721270154, 887289592085787,
  1167758509443286, 993158514026177, 739100342373966, 434574011888823, 633764764769366,
  305525906934392, 211252808557548, 581308037433813]

private def t1LogSHiArr : Array ℤ := #[
  515473355395961, 849959402570662, 303225715885793, 851705440229469, 806245425501407,
  715566669225966, 302271208850153, 1182091015472655, 365734966047686, 739279131142944,
  1219843791408411, 1922994935746155, 636700728472568, 2055675946922807, 1605594935746228,
  802995624694194, 969444202777907, 683973540762167, 767493278726768, 373497782611831,
  347297427945205, 928758981900248, 302092994439227, 680903809228376, 711611270775955,
  319226970706863, 299995380147484, 367326310907461, 1768005732961531, 412735459711972,
  1330394935764237, 324084061921559, 922329482884367, 485682111226887, 407653265708984,
  1278761228892595, 310557780462172, 767791693691314, 570326252321262, 1332089527288712,
  943014730941701, 432764955619980, 295935152596301, 583630130387202, 902558538239925,
  259935685714786, 938222464115461, 396425877066784, 1115590665959067, 368875062729879,
  1417489527281446, 356824661096921, 1157190665405391, 455525329060376, 418140461596323,
  1507289527280105, 231659716260238, 553589613162577, 454801052959911, 965700003683655,
  959814727264419, 647219497572921, 214845168781002, 470895667937925, 585065064064884,
  1067158879110276, 959105069145522, 407660037719249, 832244910003776, 1313244154218163,
  837891568713516, 1310105020154051, 770007455189858, 349446239452549, 899843890547991,
  530356129638748, 314352093423593, 297957290970876, 839195269755051, 440233572456662,
  490553627692780, 312164020478670, 831091649393056, 1286105020181053, 927444266766368,
  476978082190121, 361709491847604, 962505065921965, 337573837015831, 342582209302197,
  500934691967253, 525970944520317, 422522317732403, 307513582791714, 654408390691800,
  1180194936110800, 1256790665036997, 1406990664981687, 317085923567407, 1693289527279845,
  422630802257379, 355503293334792, 1352161228872752, 319018848808569, 483485086777835,
  229083370308816, 646624634172515, 1204022457764973, 943758521994844, 1727958509299408,
  180103158037586, 1130422457870244, 508574749059711, 503195721922843, 772161876912038,
  246114261618850, 862790818842584, 319731425806817, 357649721270156, 887289592085789,
  1167758509443288, 993158514026179, 739100342373968, 434574011888825, 633764764769368,
  305525906934394, 211252808557550, 581308037433815]

private def w16LogLo : Array ℤ := #[
  0, 69314718055994, 109861228866810, 138629436111988, 160943791243409, 179175946922805,
  194591014905530, 207944154167983, 219722457733621, 230258509299404, 239789527279836,
  248490664978799, 256494935746153, 263905732961525, 270805020110220, 277258872223977]

private def w16LogHi : Array ℤ := #[
  0, 69314718055996, 109861228866812, 138629436111990, 160943791243411, 179175946922807,
  194591014905532, 207944154167985, 219722457733623, 230258509299406, 239789527279838,
  248490664978801, 256494935746155, 263905732961527, 270805020110222, 277258872223979]

/-- Eigenvector weights $W_i = i + 1$ ($i = 0, \dots, 15$) in Section 4.3
(``). -/
def table1Weights : Fin 16 → ℝ := fun i ↦ (i.1 + 1 : ℝ)

lemma table1Weights_def (i : Fin 16) : table1Weights i = (i.1 + 1 : ℝ) := by
  rw [table1Weights]

lemma table1Weights_pos (i : Fin 16) : 0 < table1Weights i := by
  rw [table1Weights_def]; positivity

/-- Free couplings $K_{T \cup \{\omega^7\}}$ from Table 1 (``). -/
noncomputable def table1KFree (T : Finset (Fin 7)) : ℝ :=
  (t1KFreeArr[(table1RowIdx T).1]! : ℝ) / 1000

private lemma table1KFree_def (T : Finset (Fin 7)) :
    table1KFree T = (t1KFreeArr[(table1RowIdx T).1]! : ℝ) / 1000 := by
  rw [table1KFree]

/-- Tabulated derived couplings $K_S$ from Table 1 (``). -/
noncomputable def table1KTable (idx : Fin 128) : ℝ :=
  (t1KTabArr[idx.1]! : ℝ) / 10 ^ 12

private lemma table1KTable_def (idx : Fin 128) :
    table1KTable idx = (t1KTabArr[idx.1]! : ℝ) / 10 ^ 12 := by
  rw [table1KTable]

private def arrGetZ (a : Array ℤ) (i : ℕ) : ℤ :=
  a.toList.getD i 0

private lemma arrGetZ_eq (a : Array ℤ) (i : ℕ) : arrGetZ a i = a[i]! := by
  simp [arrGetZ, Array.getElem!_eq_getD]

/-- Public verification of representative entries in Table 1 (``). -/
theorem table1_sample_values :
    table1KFree ∅ = -959 / 1000 ∧
    table1KFree {6} = -533 / 1000 ∧
    table1KFree {0} = -712 / 1000 ∧
    table1KFree Finset.univ = 574 / 1000 ∧
    table1KTable 0 = 0 ∧
    table1KTable 1 = -379046232278 / 10 ^ 12 ∧
    table1KTable 127 = -105426815869 / 10 ^ 12 := by
  have hr0 : (table1RowIdx ∅).1 = 0 := by rw [table1RowIdx_def]; decide
  have hr1 : (table1RowIdx {6}).1 = 1 := by rw [table1RowIdx_def]; decide
  have hr64 : (table1RowIdx {0}).1 = 64 := by rw [table1RowIdx_def]; decide
  have hr127 : (table1RowIdx Finset.univ).1 = 127 := by rw [table1RowIdx_def]; decide
  have hv127 : (127 : Fin 128).1 = 127 := rfl
  have hf0 : arrGetZ t1KFreeArr 0 = -959 := by decide
  have hf1 : arrGetZ t1KFreeArr 1 = -533 := by decide
  have hf64 : arrGetZ t1KFreeArr 64 = -712 := by decide
  have hf127 : arrGetZ t1KFreeArr 127 = 574 := by decide
  have ht0 : arrGetZ t1KTabArr 0 = 0 := by decide
  have ht1 : arrGetZ t1KTabArr 1 = -379046232278 := by decide
  have ht127 : arrGetZ t1KTabArr 127 = -105426815869 := by decide
  simp only [table1KFree_def, table1KTable_def, ← arrGetZ_eq, hr0, hr1, hr64, hr127,
    Fin.val_zero, Fin.val_one, hv127, hf0, hf1, hf64, hf127, ht0, ht1, ht127]
  norm_num

end Table1Data

/-! ### 3. Stage A: Certified integer energies and `expIvlQ` log-sum bounds -/

section StageA

private def forceZ {β : Type} (x : ℤ) (k : ℤ → β) : β :=
  match x with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

private lemma forceZ_eq {β : Type} (x : ℤ) (k : ℤ → β) : forceZ x k = k x := by
  cases x <;> rfl

private def sumPow2 (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, lo => f lo
  | d + 1, lo => sumPow2 f d lo + sumPow2 f d (lo + 2 ^ d)

private lemma sumPow2_eq_sum (f : ℕ → ℤ) (d lo : ℕ) :
    sumPow2 f d lo = ∑ i ∈ Finset.range (2 ^ d), f (lo + i) := by
  induction d generalizing lo with
  | zero => simp [sumPow2]
  | succ d ih =>
    rw [sumPow2, ih lo, ih (lo + 2 ^ d), pow_succ', two_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_assoc]

private lemma sumPow2_seven_eq (f : ℕ → ℤ) :
    sumPow2 f 7 0 = ∑ k : Fin 128, f k.1 := by
  rw [sumPow2_eq_sum, show (2 ^ 7 : ℕ) = 128 from rfl,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ f (0 + k))]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

private lemma sumPow2_seven_lt127_eq (f : ℕ → ℤ) :
    sumPow2 (fun m ↦ if m < 127 then f m else 0) 7 0 = ∑ m : Fin 127, f m.1 := by
  rw [sumPow2_seven_eq, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun m _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd m.isLt h)

private def bitSpin (m i : ℕ) : ℤ :=
  if (m / 2 ^ i) % 2 = 1 then 1 else -1

private def subsetSpinProd (idx m : ℕ) : ℤ :=
  (if (idx / 64) % 2 = 1 then bitSpin m 0 else 1) *
  (if (idx / 32) % 2 = 1 then bitSpin m 1 else 1) *
  (if (idx / 16) % 2 = 1 then bitSpin m 2 else 1) *
  (if (idx / 8) % 2 = 1 then bitSpin m 3 else 1) *
  (if (idx / 4) % 2 = 1 then bitSpin m 4 else 1) *
  (if (idx / 2) % 2 = 1 then bitSpin m 5 else 1) *
  (if idx % 2 = 1 then bitSpin m 6 else 1)

private lemma bitSpin_eq_one_or_neg_one (m i : ℕ) :
    bitSpin m i = 1 ∨ bitSpin m i = -1 := by
  rw [bitSpin]; split_ifs <;> simp

private lemma subsetSpinProd_eq_one_or_neg_one (idx m : ℕ) :
    subsetSpinProd idx m = 1 ∨ subsetSpinProd idx m = -1 := by
  have hm : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → a * b = 1 ∨ a * b = -1 := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  have hf : ∀ (P : Prop) [Decidable P] (i : ℕ),
      (if P then bitSpin m i else 1) = 1 ∨ (if P then bitSpin m i else 1) = -1 := by
    intro P _ i; split_ifs; exacts [bitSpin_eq_one_or_neg_one m i, Or.inl rfl]
  rw [subsetSpinProd]
  exact hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (hf _ 0) (hf _ 1)) (hf _ 2))
    (hf _ 3)) (hf _ 4)) (hf _ 5)) (hf _ 6)

private lemma subsetSpinProd_cast_eq (idx m : Fin 128) :
    (subsetSpinProd idx.1 m.1 : ℝ) = isingSpinProd (table1BitFinset idx.1) (finToSpin7 m) := by
  rw [isingSpinProd_def, table1BitFinset_def, Finset.prod_filter]
  have hterm : ∀ i : Fin 7,
      (if (idx.1 / 2 ^ (6 - i.1)) % 2 = 1 then isingSpin (finToSpin7 m i) else 1) =
        if (idx.1 / 2 ^ (6 - i.1)) % 2 = 1 then (bitSpin m.1 i.1 : ℝ) else 1 := fun i ↦ by
    split_ifs <;> [simp [finToSpin7_def, bitSpin, isingSpin_def]; rfl]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_one]
  simp only [Fin.val_zero, Fin.val_succ, subsetSpinProd]
  norm_num [Nat.div_one]
  ring

private def okEInt (m : ℕ) : Bool :=
  decide (sumPow2 (fun k ↦ arrGetZ t1KFreeArr k * subsetSpinProd k m) 7 0 =
    arrGetZ t1EIntArr m)

private lemma check_okEInt : checkPow2 okEInt 7 0 = true := by decide

private lemma freeBoundaryEnergy_table1 (m : Fin 128) (σ7 : Bool) :
    freeBoundaryEnergy table1KFree (finToSpin7 m) σ7 =
      ((t1EIntArr[m.1]! : ℝ) / 1000) * isingSpin σ7 := by
  rw [freeBoundaryEnergy_def, ← Finset.sum_mul,
    Fintype.sum_equiv table1RowEquiv _
      (fun k : Fin 128 ↦
        table1KFree (table1RowEquiv.symm k) *
          isingSpinProd (table1RowEquiv.symm k) (finToSpin7 m))
      (fun _ ↦ by rw [Equiv.symm_apply_apply])]
  have hterm : ∀ k : Fin 128,
      table1KFree (table1RowEquiv.symm k) * isingSpinProd (table1RowEquiv.symm k) (finToSpin7 m) =
        ((t1KFreeArr[k.1]! * subsetSpinProd k.1 m.1 : ℤ) : ℝ) / 1000 := fun k ↦ by
    rw [table1KFree_def, ← table1RowEquiv_apply, table1RowEquiv.apply_symm_apply k,
      table1RowEquiv_symm_apply, ← subsetSpinProd_cast_eq k m]
    push_cast; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_div]
  have hsum_int :
      (∑ k : Fin 128, t1KFreeArr[k.1]! * subsetSpinProd k.1 m.1) = t1EIntArr[m.1]! := by
    have hchk := of_decide_eq_true (forall_fin_pow2_of_checkPow2 7 okEInt check_okEInt m)
    rw [sumPow2_seven_eq] at hchk
    simpa [arrGetZ_eq] using hchk
  rw [show (∑ k : Fin 128, ((t1KFreeArr[k.1]! * subsetSpinProd k.1 m.1 : ℤ) : ℝ)) =
      ((∑ k : Fin 128, t1KFreeArr[k.1]! * subsetSpinProd k.1 m.1 : ℤ) : ℝ) by push_cast; rfl,
    hsum_int]

private def wIdxTrueNat (m : ℕ) : ℕ :=
  (if (m / 2) % 2 = 1 then 0 else 1) +
  2 * (if (m / 8) % 2 = 1 then 0 else 1) +
  4 * (if (m / 32) % 2 = 1 then 0 else 1)

private def wIdxNat (m : ℕ) : ℕ :=
  (if m % 2 = 1 then 0 else 1) +
  2 * (if (m / 4) % 2 = 1 then 0 else 1) +
  4 * (if (m / 16) % 2 = 1 then 0 else 1) +
  8 * (if (m / 64) % 2 = 1 then 0 else 1)

private lemma cube3DBitIdx_true_eq (m : Fin 128) (σ7 : Bool) :
    (cube3DBitIdx (finToSpin7 m 1) (finToSpin7 m 3) (finToSpin7 m 5) σ7).1 =
      wIdxTrueNat m.1 + if σ7 then 0 else 8 := by
  simp only [cube3DBitIdx_def, finToSpin7_def, wIdxTrueNat]
  norm_num

private lemma cube3DBitIdx_eval_eq (m : Fin 128) :
    (cube3DBitIdx (finToSpin7 m 0) (finToSpin7 m 2) (finToSpin7 m 4) (finToSpin7 m 6)).1 =
      wIdxNat m.1 := by
  simp only [cube3DBitIdx_def, finToSpin7_def, wIdxNat]
  norm_num

private def scale14 : ℤ := 100000000000000

private def expIvlZero : ℕ × ℕ := expIvlQ 0 1

private def okLogS (m : ℕ) : Bool :=
  forceZ (arrGetZ t1EIntArr m) fun e ↦
    forceZ (arrGetZ t1LogSLoArr m) fun aLo ↦
      forceZ (arrGetZ t1LogSHiArr m) fun aHi ↦
        let u1 := wIdxTrueNat m + 1
        let u2 := u1 + 8
        let ePos := expIvlQ e 1000
        let eNeg := expIvlQ (-e) 1000
        decide ((expIvlQ aLo scale14).2 * 1 ≤ u1 * ePos.1 + u2 * eNeg.1) &&
        decide (u1 * ePos.2 + u2 * eNeg.2 ≤ (expIvlQ aHi scale14).1 * 1)

private def okW16Log (w : ℕ) : Bool :=
  if w = 0 then true
  else
    forceZ (arrGetZ w16LogLo w) fun aLo ↦
      forceZ (arrGetZ w16LogHi w) fun aHi ↦
        decide ((expIvlQ aLo scale14).2 * 1 ≤ (w + 1) * expIvlZero.1 + 0 * expIvlZero.1) &&
        decide ((w + 1) * expIvlZero.2 + 0 * expIvlZero.2 ≤ (expIvlQ aHi scale14).1 * 1)

private lemma check_okLogS : checkPow2 okLogS 7 0 = true := by decide

private lemma check_okW16Log : checkPow2 okW16Log 4 0 = true := by decide

private lemma table1_logS_bounds (m : Fin 128) :
    (t1LogSLoArr[m.1]! : ℝ) / 10 ^ 14 ≤
        Real.log (∑ σ7 : Bool,
          Real.exp (freeBoundaryEnergy table1KFree (finToSpin7 m) σ7) *
            table1Weights (cube3DBitIdx (finToSpin7 m 1) (finToSpin7 m 3) (finToSpin7 m 5) σ7)) ∧
      Real.log (∑ σ7 : Bool,
          Real.exp (freeBoundaryEnergy table1KFree (finToSpin7 m) σ7) *
            table1Weights (cube3DBitIdx (finToSpin7 m 1) (finToSpin7 m 3) (finToSpin7 m 5) σ7)) ≤
        (t1LogSHiArr[m.1]! : ℝ) / 10 ^ 14 := by
  have hchk := forall_fin_pow2_of_checkPow2 7 okLogS check_okLogS m
  simp only [okLogS, forceZ_eq, arrGetZ_eq, Bool.and_eq_true] at hchk
  have hb := log_two_exp_sum_mem_Icc_of_ivl (n₁ := t1EIntArr[m.1]!) (n₂ := -t1EIntArr[m.1]!)
    (den := 1000) (u₁ := wIdxTrueNat m.1 + 1) (u₂ := wIdxTrueNat m.1 + 1 + 8) (dW := 1)
    (aLo := t1LogSLoArr[m.1]!) (aHi := t1LogSHiArr[m.1]!) (denA := scale14)
    (by decide) (by decide) (by decide) (Or.inl (Nat.succ_pos _))
    (of_decide_eq_true hchk.1) (of_decide_eq_true hchk.2)
  have hsum : (∑ σ7 : Bool,
      Real.exp (freeBoundaryEnergy table1KFree (finToSpin7 m) σ7) *
        table1Weights (cube3DBitIdx (finToSpin7 m 1) (finToSpin7 m 3) (finToSpin7 m 5) σ7)) =
      (((wIdxTrueNat m.1 + 1 : ℕ) : ℝ) / (1 : ℕ)) *
          Real.exp ((t1EIntArr[m.1]! : ℝ) / (1000 : ℤ)) +
        (((wIdxTrueNat m.1 + 1 + 8 : ℕ) : ℝ) / (1 : ℕ)) *
          Real.exp ((-t1EIntArr[m.1]! : ℝ) / (1000 : ℤ)) := by
    rw [Fintype.sum_bool]
    simp only [freeBoundaryEnergy_table1, isingSpin_true, isingSpin_false, mul_one, mul_neg,
      table1Weights_def, cube3DBitIdx_true_eq, ↓reduceIte, Bool.false_eq_true]
    push_cast; ring
  rw [hsum]
  norm_num [scale14] at hb ⊢
  exact hb

private lemma table1_w16Log_bounds (w : Fin 16) :
    (w16LogLo[w.1]! : ℝ) / 10 ^ 14 ≤ Real.log (table1Weights w) ∧
      Real.log (table1Weights w) ≤ (w16LogHi[w.1]! : ℝ) / 10 ^ 14 := by
  by_cases hw : w.1 = 0
  · have hw0 : w = 0 := Fin.ext hw
    subst hw0
    have h0 : w16LogLo[0]! = 0 ∧ w16LogHi[0]! = 0 := by decide
    simp only [table1Weights_def, Fin.val_zero, h0.1, h0.2]
    norm_num
  · have hchk := forall_fin_pow2_of_checkPow2 4 okW16Log check_okW16Log w
    simp only [okW16Log, ite_eq_right_iff.mpr (fun h ↦ absurd h hw),
      forceZ_eq, arrGetZ_eq, Bool.and_eq_true] at hchk
    have hb := log_two_exp_sum_mem_Icc_of_ivl (n₁ := 0) (n₂ := 0) (den := 1)
      (u₁ := w.1 + 1) (u₂ := 0) (dW := 1) (aLo := w16LogLo[w.1]!) (aHi := w16LogHi[w.1]!)
      (denA := scale14) (by decide) (by decide) (by decide) (Or.inl (Nat.succ_pos _))
      (of_decide_eq_true hchk.1) (of_decide_eq_true hchk.2)
    have hval : (((w.1 + 1 : ℕ) : ℝ) / (1 : ℕ)) * Real.exp ((0 : ℤ) / (1 : ℤ)) +
        (((0 : ℕ) : ℝ) / (1 : ℕ)) * Real.exp ((0 : ℤ) / (1 : ℤ)) = table1Weights w := by
      rw [table1Weights_def]; push_cast; simp
    rw [hval] at hb
    norm_num [scale14] at hb ⊢
    exact hb

private def aLoInt (m : ℕ) : ℤ :=
  arrGetZ t1LogSLoArr m - arrGetZ t1LogSHiArr 127 - arrGetZ w16LogHi (wIdxNat m)

private def aHiInt (m : ℕ) : ℤ :=
  arrGetZ t1LogSHiArr m - arrGetZ t1LogSLoArr 127 - arrGetZ w16LogLo (wIdxNat m)

private lemma table1_rhsVec_bounds (m : Fin 128) :
    (aLoInt m.1 : ℝ) / 10 ^ 14 ≤ cube3DRhsVec table1Weights table1KFree (finToSpin7 m) ∧
      cube3DRhsVec table1Weights table1KFree (finToSpin7 m) ≤ (aHiInt m.1 : ℝ) / 10 ^ 14 := by
  rw [cube3DRhsVec_def]
  have hm := table1_logS_bounds m
  have h127 := table1_logS_bounds ⟨127, by decide⟩
  rw [finToSpin7_last] at h127
  have hw0 : Real.log (table1Weights 0) = 0 := by simp [table1Weights_def]
  have hw := table1_w16Log_bounds
    (cube3DBitIdx (finToSpin7 m 0) (finToSpin7 m 2) (finToSpin7 m 4) (finToSpin7 m 6))
  rw [cube3DBitIdx_eval_eq m] at hw
  simp only [aLoInt, aHiInt, arrGetZ_eq]
  push_cast
  constructor <;> linarith [hm.1, hm.2, h127.1, h127.2, hw.1, hw.2]

end StageA

/-! ### 4. Stage B: Certified derived couplings (``) -/

section StageB

private def whSumLo (idx : ℕ) : ℤ :=
  sumPow2 (fun m ↦ if m < 127 then
    (if subsetSpinProd idx m = 1 then -aHiInt m else aLoInt m) else 0) 7 0

private def whSumHi (idx : ℕ) : ℤ :=
  sumPow2 (fun m ↦ if m < 127 then
    (if subsetSpinProd idx m = 1 then -aLoInt m else aHiInt m) else 0) 7 0

private def okDerived (idx : ℕ) : Bool :=
  if idx = 0 then true
  else
    forceZ (arrGetZ t1KTabArr idx) fun kt0 ↦
      let kt := 12800 * kt0
      decide (Int.natAbs (whSumLo idx - kt) ≤ 12800) &&
      decide (Int.natAbs (whSumHi idx - kt) ≤ 12800)

private lemma check_okDerived : checkPow2 okDerived 7 0 = true := by decide

private lemma table1_derivedCouplings_ivl (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (idx : Fin 128) (hidx : idx.1 ≠ 0) :
    (whSumLo idx.1 : ℝ) / (128 * 10 ^ 14) ≤
        disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2)
          (cube3DProfile L hL0 hL1 hL2 table1Weights) table1KFree (table1Subset idx hidx) ∧
      disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2)
          (cube3DProfile L hL0 hL1 hL2 table1Weights) table1KFree (table1Subset idx hidx) ≤
        (whSumHi idx.1 : ℝ) / (128 * 10 ^ 14) := by
  rw [cube3D_disorderDerivedCoupling_eq]
  rw [← Fintype.sum_equiv nonAllTrueBool7Equiv.symm
    (fun m : Fin 127 ↦ isingSpinProd (table1Subset idx hidx).1 (finToSpin7 ⟨m.1, by omega⟩) *
      cube3DRhsVec table1Weights table1KFree (finToSpin7 ⟨m.1, by omega⟩))
    (fun σ : NonAllTrueBool 7 ↦ isingSpinProd (table1Subset idx hidx).1 σ.1 *
      cube3DRhsVec table1Weights table1KFree σ.1)
    (fun _ ↦ rfl)]
  have hneg : -(∑ m : Fin 127,
      isingSpinProd (table1Subset idx hidx).1 (finToSpin7 ⟨m.1, by omega⟩) *
        cube3DRhsVec table1Weights table1KFree (finToSpin7 ⟨m.1, by omega⟩)) / (2 : ℝ) ^ 7 =
      (∑ m : Fin 127,
        -(isingSpinProd (table1Subset idx hidx).1 (finToSpin7 ⟨m.1, by omega⟩) *
          cube3DRhsVec table1Weights table1KFree (finToSpin7 ⟨m.1, by omega⟩))) / 128 := by
    rw [Finset.sum_neg_distrib]; norm_num
  rw [hneg]
  have hterm : ∀ m : Fin 127,
      ((if subsetSpinProd idx.1 m.1 = 1 then -aHiInt m.1 else aLoInt m.1 : ℤ) : ℝ) / 10 ^ 14 ≤
          -(isingSpinProd (table1Subset idx hidx).1 (finToSpin7 ⟨m.1, by omega⟩) *
            cube3DRhsVec table1Weights table1KFree (finToSpin7 ⟨m.1, by omega⟩)) ∧
        -(isingSpinProd (table1Subset idx hidx).1 (finToSpin7 ⟨m.1, by omega⟩) *
            cube3DRhsVec table1Weights table1KFree (finToSpin7 ⟨m.1, by omega⟩)) ≤
          ((if subsetSpinProd idx.1 m.1 = 1 then -aLoInt m.1 else aHiInt m.1 : ℤ) : ℝ) /
            10 ^ 14 := fun m ↦ by
    have hsp : isingSpinProd (table1Subset idx hidx).1 (finToSpin7 ⟨m.1, by omega⟩) =
        (subsetSpinProd idx.1 m.1 : ℝ) := by
      rw [table1Subset_def, ← subsetSpinProd_cast_eq idx ⟨m.1, by omega⟩]
    have hA := table1_rhsVec_bounds ⟨m.1, by omega⟩
    rw [hsp]
    rcases subsetSpinProd_eq_one_or_neg_one idx.1 m.1 with hs | hs <;> simp only [hs]
    · simp only [↓reduceIte, Int.cast_one, Int.cast_neg, one_mul, neg_div]
      exact ⟨by linarith [hA.2], by linarith [hA.1]⟩
    · simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul,
        neg_neg]
      exact hA
  have hsum_lo : (∑ m : Fin 127,
      ((if subsetSpinProd idx.1 m.1 = 1 then -aHiInt m.1 else aLoInt m.1 : ℤ) : ℝ) / 10 ^ 14) ≤
      ∑ m : Fin 127, -(isingSpinProd (table1Subset idx hidx).1 (finToSpin7 ⟨m.1, by omega⟩) *
        cube3DRhsVec table1Weights table1KFree (finToSpin7 ⟨m.1, by omega⟩)) :=
    Finset.sum_le_sum fun m _ ↦ (hterm m).1
  have hsum_hi : (∑ m : Fin 127,
      -(isingSpinProd (table1Subset idx hidx).1 (finToSpin7 ⟨m.1, by omega⟩) *
        cube3DRhsVec table1Weights table1KFree (finToSpin7 ⟨m.1, by omega⟩))) ≤
      ∑ m : Fin 127,
        ((if subsetSpinProd idx.1 m.1 = 1 then -aLoInt m.1 else aHiInt m.1 : ℤ) : ℝ) / 10 ^ 14 :=
    Finset.sum_le_sum fun m _ ↦ (hterm m).2
  have hwh1 : whSumLo idx.1 =
      ∑ m : Fin 127, if subsetSpinProd idx.1 m.1 = 1 then -aHiInt m.1 else aLoInt m.1 :=
    sumPow2_seven_lt127_eq _
  have hwh2 : whSumHi idx.1 =
      ∑ m : Fin 127, if subsetSpinProd idx.1 m.1 = 1 then -aLoInt m.1 else aHiInt m.1 :=
    sumPow2_seven_lt127_eq _
  have hcast1 : (∑ m : Fin 127,
      ((if subsetSpinProd idx.1 m.1 = 1 then -aHiInt m.1 else aLoInt m.1 : ℤ) : ℝ) / 10 ^ 14) =
      (whSumLo idx.1 : ℝ) / 10 ^ 14 := by
    rw [← Finset.sum_div, hwh1]; push_cast; rfl
  have hcast2 : (∑ m : Fin 127,
      ((if subsetSpinProd idx.1 m.1 = 1 then -aLoInt m.1 else aHiInt m.1 : ℤ) : ℝ) / 10 ^ 14) =
      (whSumHi idx.1 : ℝ) / 10 ^ 14 := by
    rw [← Finset.sum_div, hwh2]; push_cast; rfl
  rw [hcast1] at hsum_lo
  rw [hcast2] at hsum_hi
  constructor
  · have h := div_le_div_of_nonneg_right hsum_lo (by norm_num : (0 : ℝ) ≤ 128)
    rw [div_div, mul_comm ((10 : ℝ) ^ 14) 128] at h
    exact h
  · have h := div_le_div_of_nonneg_right hsum_hi (by norm_num : (0 : ℝ) ≤ 128)
    rw [div_div, mul_comm ((10 : ℝ) ^ 14) 128] at h
    exact h

/-- Certified verification of all 127 derived couplings in Table 1 (``) to
within `≤ 1 / 10 ^ 12`, for arbitrary 3D lattice dimensions $L_0 \ge 3, L_1, L_2 \ge 2$. -/
theorem table1_derivedCouplings_eq (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (idx : Fin 128) (hidx : idx.1 ≠ 0) :
    |disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2)
        (cube3DProfile L hL0 hL1 hL2 table1Weights) table1KFree (table1Subset idx hidx) -
      table1KTable idx| ≤ 1 / 10 ^ 12 := by
  have hivl := table1_derivedCouplings_ivl L hL0 hL1 hL2 idx hidx
  have hchk := forall_fin_pow2_of_checkPow2 7 okDerived check_okDerived idx
  simp only [okDerived, ite_eq_right_iff.mpr (fun h ↦ absurd h hidx),
    forceZ_eq, arrGetZ_eq, Bool.and_eq_true] at hchk
  have h1 : Int.natAbs (whSumLo idx.1 - 12800 * t1KTabArr[idx.1]!) ≤ 12800 :=
    of_decide_eq_true hchk.1
  have h2 : Int.natAbs (whSumHi idx.1 - 12800 * t1KTabArr[idx.1]!) ≤ 12800 :=
    of_decide_eq_true hchk.2
  have h1Z : (-12800 : ℤ) ≤ whSumLo idx.1 - 12800 * t1KTabArr[idx.1]! := by omega
  have h2Z : whSumHi idx.1 - 12800 * t1KTabArr[idx.1]! ≤ 12800 := by omega
  have h1R : (-12800 : ℝ) ≤ (whSumLo idx.1 : ℝ) - 12800 * (t1KTabArr[idx.1]! : ℝ) := by
    exact_mod_cast h1Z
  have h2R : (whSumHi idx.1 : ℝ) - 12800 * (t1KTabArr[idx.1]! : ℝ) ≤ 12800 := by
    exact_mod_cast h2Z
  rw [table1KTable_def, abs_le]
  constructor
  · have : -(1 / (10 : ℝ) ^ 12) ≤
        (whSumLo idx.1 : ℝ) / (128 * 10 ^ 14) - (t1KTabArr[idx.1]! : ℝ) / 10 ^ 12 := by
      linarith
    linarith [hivl.1]
  · have : (whSumHi idx.1 : ℝ) / (128 * 10 ^ 14) - (t1KTabArr[idx.1]! : ℝ) / 10 ^ 12 ≤
        1 / (10 : ℝ) ^ 12 := by
      linarith
    linarith [hivl.2]

/-- Subset-quantified Table 1 certification over all $S : \mathrm{NonemptySubset}\,7$. -/
theorem table1_all_derivedCouplings_via_finset (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (S : NonemptySubset 7) :
    |disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2)
        (cube3DProfile L hL0 hL1 hL2 table1Weights) table1KFree S -
      table1KTable (table1RowIdx S.1)| ≤ 1 / 10 ^ 12 := by
  have h := table1_derivedCouplings_eq L hL0 hL1 hL2 (table1RowIdx S.1)
    (table1RowIdx_ne_zero_of_nonempty S)
  rwa [table1Subset_table1RowIdx S] at h

end StageB

/-! ### 5. Stage C: $\lambda_{\max}$, free energy, and limits (``) -/

section StageC

private lemma sum_nonempty_isingSpinProd_eq_neg_one {n : ℕ} {σ : Fin n → Bool}
    (hσ : σ ≠ fun _ ↦ true) :
    ∑ S : NonemptySubset n, isingSpinProd S.1 σ = -1 := by
  have hpow : ∑ S : Finset (Fin n), isingSpinProd S σ = ∏ i : Fin n, (isingSpin (σ i) + 1) := by
    have h := (Fintype.prod_add (fun i : Fin n ↦ isingSpin (σ i)) (fun _ : Fin n ↦ (1 : ℝ))).symm
    refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans h
    rw [isingSpinProd_def, Finset.prod_const_one, mul_one]
  have hne : ∃ k : Fin n, σ k = false := by
    by_contra h
    push Not at h
    exact hσ (funext fun i ↦ Bool.eq_true_of_not_eq_false (h i))
  obtain ⟨k, hk⟩ := hne
  have hzero : ∑ S : Finset (Fin n), isingSpinProd S σ = 0 := by
    rw [hpow]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  have hsp : ∑ S : Finset (Fin n), isingSpinProd S σ =
      (∑ S : NonemptySubset n, isingSpinProd S.1 σ) +
        ∑ S : { S : Finset (Fin n) // ¬ S.Nonempty }, isingSpinProd S.1 σ :=
    (Fintype.sum_subtype_add_sum_subtype (fun S : Finset (Fin n) ↦ S.Nonempty)
      (fun S ↦ isingSpinProd S σ)).symm
  have hempty : ∑ S : { S : Finset (Fin n) // ¬ S.Nonempty }, isingSpinProd S.1 σ = 1 := by
    have huniq : (Finset.univ : Finset { S : Finset (Fin n) // ¬ S.Nonempty }) =
        {⟨∅, by simp⟩} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff,
        Finset.not_nonempty_iff_eq_empty.mp S.2]
    rw [huniq, Finset.sum_singleton, isingSpinProd_empty]
  linarith

/-- Walsh--Hadamard sum identity for the 3D cube: the sum of all 127 derived couplings equals
$\frac{1}{128} \sum_{\sigma \ne (+1)^7} A_\sigma$. -/
theorem sum_nonemptySubset_disorderDerivedCoupling_eq (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0)
    (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2) (W : Fin 16 → ℝ) (K_free : Finset (Fin 7) → ℝ) :
    (∑ S : NonemptySubset 7,
      disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2)
        (cube3DProfile L hL0 hL1 hL2 W) K_free S) =
      (∑ m : Fin 127, cube3DRhsVec W K_free (finToSpin7 ⟨m.1, by omega⟩)) / 128 := by
  simp_rw [cube3D_disorderDerivedCoupling_eq]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_comm]
  have hterm : ∀ σ : NonAllTrueBool 7,
      (∑ S : NonemptySubset 7, isingSpinProd S.1 σ.1 * cube3DRhsVec W K_free σ.1) =
        -cube3DRhsVec W K_free σ.1 := fun σ ↦ by
    rw [← Finset.sum_mul, sum_nonempty_isingSpinProd_eq_neg_one σ.2, neg_one_mul]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_neg_distrib, neg_neg,
    ← Fintype.sum_equiv nonAllTrueBool7Equiv.symm
      (fun m : Fin 127 ↦ cube3DRhsVec W K_free (finToSpin7 ⟨m.1, by omega⟩))
      (fun σ : NonAllTrueBool 7 ↦ cube3DRhsVec W K_free σ.1) (fun _ ↦ rfl)]
  norm_num

private def aSumLo127 : ℤ :=
  sumPow2 (fun m ↦ if m < 127 then aLoInt m else 0) 7 0

private def aSumHi127 : ℤ :=
  sumPow2 (fun m ↦ if m < 127 then aHiInt m else 0) 7 0

private lemma log_lam_num_eq :
    aSumLo127 + 128 * arrGetZ t1LogSLoArr 127 = 67914841567407778 ∧
      aSumHi127 + 128 * arrGetZ t1LogSHiArr 127 = 67914841567408782 := by
  decide

private lemma table1_lam_exp_lo_dec :
    201511609971956 * 10 ^ 8 ≤ (expIvlQ 67914841567407778 12800000000000000).1 := by
  decide

private lemma table1_lam_exp_hi_dec :
    (expIvlQ 67914841567408782 12800000000000000).2 ≤ 201511609971973 * 10 ^ 8 := by
  decide

/-- Certified verification of ``: $\lambda_{\max} \approx 201.511609971965$
and $-f / (k_B T) = \ln \lambda_{\max} \approx 5.305846997454$ to within `< 1 / 10 ^ 10`. -/
theorem table1_lambdaMax_and_freeEnergy (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) :
    let lam := disorderLambdaMax (cube3DSupport L hL0 hL1 hL2)
      (cube3DProfile L hL0 hL1 hL2 table1Weights) table1KFree
    |lam - 201.511609971965| < 1 / 10 ^ 10 ∧
      |Real.log lam - 5.305846997454| < 1 / 10 ^ 10 := by
  intro lam
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    refine disorderLambdaMax_pos _ (fun τ ↦ ?_) _
    rw [cube3DProfile_apply]
    exact table1Weights_pos _
  have hlog_eq : Real.log lam =
      (∑ m : Fin 127, cube3DRhsVec table1Weights table1KFree (finToSpin7 ⟨m.1, by omega⟩)) / 128 +
        Real.log (∑ σ7 : Bool, Real.exp (freeBoundaryEnergy table1KFree (fun _ ↦ true) σ7) *
          table1Weights (cube3DBitIdx true true true σ7)) := by
    have hsum_k := sum_nonemptySubset_disorderDerivedCoupling_eq L hL0 hL1 hL2
      table1Weights table1KFree
    simp_rw [cube3D_disorderDerivedCoupling_eq] at hsum_k
    have hlam_eq := cube3D_disorderLambdaMax_eq L hL0 hL1 hL2 table1Weights table1KFree
    change lam = _ at hlam_eq
    have hw0 : table1Weights 0 = 1 := by simp [table1Weights_def]
    have hpos_s : 0 < ∑ σ7 : Bool,
        Real.exp (freeBoundaryEnergy table1KFree (fun _ ↦ true) σ7) *
          table1Weights (cube3DBitIdx true true true σ7) :=
      Finset.sum_pos (fun σ7 _ ↦ mul_pos (Real.exp_pos _) (table1Weights_pos _))
        Finset.univ_nonempty
    rw [hlam_eq, hw0, div_one, hsum_k,
      Real.log_mul (Real.exp_ne_zero _) hpos_s.ne', Real.log_exp]
  have h127 := table1_logS_bounds ⟨127, by decide⟩
  rw [finToSpin7_last] at h127
  dsimp only at h127
  norm_num at h127
  have hsum_lo : (aSumLo127 : ℝ) / 10 ^ 14 ≤
      ∑ m : Fin 127, cube3DRhsVec table1Weights table1KFree (finToSpin7 ⟨m.1, by omega⟩) := by
    have hs_eq : aSumLo127 = ∑ m : Fin 127, aLoInt m.1 := sumPow2_seven_lt127_eq _
    rw [hs_eq]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun m _ ↦ (table1_rhsVec_bounds ⟨m.1, by omega⟩).1
  have hsum_hi : (∑ m : Fin 127,
      cube3DRhsVec table1Weights table1KFree (finToSpin7 ⟨m.1, by omega⟩)) ≤
      (aSumHi127 : ℝ) / 10 ^ 14 := by
    have hs_eq : aSumHi127 = ∑ m : Fin 127, aHiInt m.1 := sumPow2_seven_lt127_eq _
    rw [hs_eq]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun m _ ↦ (table1_rhsVec_bounds ⟨m.1, by omega⟩).2
  have hlog_lo : (67914841567407778 : ℝ) / 12800000000000000 ≤ Real.log lam := by
    have hR : ((aSumLo127 + 128 * t1LogSLoArr[127]! : ℤ) : ℝ) =
        ((67914841567407778 : ℤ) : ℝ) := by
      have h := log_lam_num_eq.1
      rw [arrGetZ_eq] at h
      exact congrArg Int.cast h
    push_cast at hR
    rw [hlog_eq, Fintype.sum_bool]
    have h1 := div_le_div_of_nonneg_right hsum_lo (by norm_num : (0 : ℝ) ≤ 128)
    rw [div_div] at h1
    norm_num at h1
    linarith [h127.1]
  have hlog_hi : Real.log lam ≤ (67914841567408782 : ℝ) / 12800000000000000 := by
    have hR : ((aSumHi127 + 128 * t1LogSHiArr[127]! : ℤ) : ℝ) =
        ((67914841567408782 : ℤ) : ℝ) := by
      have h := log_lam_num_eq.2
      rw [arrGetZ_eq] at h
      exact congrArg Int.cast h
    push_cast at hR
    rw [hlog_eq, Fintype.sum_bool]
    have h2 := div_le_div_of_nonneg_right hsum_hi (by norm_num : (0 : ℝ) ≤ 128)
    rw [div_div] at h2
    norm_num at h2
    linarith [h127.2]
  have hlog_bnd : |Real.log lam - 5.305846997454| < 1 / 10 ^ 10 := by
    rw [abs_lt]; norm_num; constructor <;> linarith
  have hexp_lo := (expIvlQ_sound 67914841567407778 12800000000000000 (by decide)).1
  have hexp_hi := (expIvlQ_sound 67914841567408782 12800000000000000 (by decide)).2
  have hlam_lo : ((expIvlQ 67914841567407778 12800000000000000).1 : ℝ) / expScaleD ≤ lam := by
    refine hexp_lo.trans ((Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hlam_pos))
    push_cast; exact hlog_lo
  have hlam_hi : lam ≤ ((expIvlQ 67914841567408782 12800000000000000).2 : ℝ) / expScaleD := by
    refine (Real.exp_log hlam_pos).symm.trans_le ((Real.exp_le_exp.mpr ?_).trans hexp_hi)
    push_cast; exact hlog_hi
  have hE : (0 : ℝ) < expScaleD := expScaleD_pos
  have hiv_lo : (201.511609971956 : ℝ) ≤
      ((expIvlQ 67914841567407778 12800000000000000).1 : ℝ) / expScaleD := by
    rw [le_div_iff₀ hE, expScaleD_def]
    have hcast : ((201511609971956 * 10 ^ 8 : ℕ) : ℝ) ≤
        ((expIvlQ 67914841567407778 12800000000000000).1 : ℝ) :=
      by exact_mod_cast table1_lam_exp_lo_dec
    norm_num at hcast ⊢; linarith
  have hiv_hi : ((expIvlQ 67914841567408782 12800000000000000).2 : ℝ) / expScaleD ≤
      (201.511609971973 : ℝ) := by
    rw [div_le_iff₀ hE, expScaleD_def]
    have hcast : ((expIvlQ 67914841567408782 12800000000000000).2 : ℝ) ≤
        ((201511609971973 * 10 ^ 8 : ℕ) : ℝ) :=
      by exact_mod_cast table1_lam_exp_hi_dec
    norm_num at hcast ⊢; linarith
  have hlam_bnd : |lam - 201.511609971965| < 1 / 10 ^ 10 := by
    rw [abs_lt]; norm_num; constructor <;> linarith
  exact ⟨hlam_bnd, hlog_bnd⟩

/-- Fixed-cross-section thermodynamic limit for Table 1 (``). -/
theorem table1_tendsto_freeEnergy (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DProfile L hL0 hL1 hL2 table1Weights
    let K := combinedCoupling table1KFree (disorderDerivedCoupling ω prof table1KFree)
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else @helicalPartition L_tot ⟨h0⟩ 7 ω K))
      atTop (𝓝 (Real.log (disorderLambdaMax ω prof table1KFree))) :=
  cube3D_tendsto_freeEnergy L hL0 hL1 hL2 table1Weights_pos table1KFree

/-- Growing-lattice thermodynamic limit for Table 1 (``) as
$L_3^{(n)} \to \infty$ with $L_1^{(n)} \ge 3, L_2^{(n)} \ge 2$. -/
theorem table1_tendsto_freeEnergy_growingLattice (L : ℕ → Fin 3 → ℕ)
    (hL0 : ∀ n, 3 ≤ L n 0) (hL1 : ∀ n, 2 ≤ L n 1) (hL2 : ∀ n, 2 ≤ L n 2)
    (hL2_inf : Tendsto (fun n ↦ (L n 2 : ℝ)) atTop atTop) :
    let L_std : Fin 3 → ℕ := ![3, 2, 2]
    let ω_std := cube3DSupport L_std (by decide) (by decide) (by decide)
    let prof_std := cube3DProfile L_std (by decide) (by decide) (by decide) table1Weights
    Tendsto (fun n ↦
        let ω_n := cube3DSupport (L n) (hL0 n) (hL1 n) (hL2 n)
        let prof_n := cube3DProfile (L n) (hL0 n) (hL1 n) (hL2 n) table1Weights
        let K_n := combinedCoupling table1KFree (disorderDerivedCoupling ω_n prof_n table1KFree)
        let _ : NeZero (latticeSize (L n)) := ⟨(latticeSize_pos fun i ↦ by
          fin_cases i <;> dsimp <;> (have := hL0 n; have := hL1 n; have := hL2 n; omega)).ne'⟩
        (latticeSize (L n) : ℝ)⁻¹ *
          Real.log (helicalPartition (latticeSize (L n)) ω_n K_n))
      atTop (𝓝 (Real.log (disorderLambdaMax ω_std prof_std table1KFree))) :=
  cube3D_tendsto_freeEnergy_growingLattice L hL0 hL1 hL2 hL2_inf table1Weights_pos table1KFree

end StageC

end Papers.arxiv_2103_08425

end
