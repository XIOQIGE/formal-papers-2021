module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaš Šemrl, "Domain Range Semigroups and
   Finite Representations", arXiv:2106.02709, https://arxiv.org/abs/2106.02709. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02709.DemonicRefinement
public import Papers.arxiv_2106_02709.Networks

/-!
# The Family `S_n`, Non-Representability (Lemma 4), and Source Counterexamples

Formalization of the `{D, R, *}`-structures `S_n` (`main.tex:309-375`) of Jaš Šemrl, *Domain Range
Semigroups and Finite Representations* (`arXiv:2106.02709`), including:

* the associative `{D, R, *}`-structure `Sn n` (with the three compositions
  `d_i * cdb_i = db_i`, `cd_i * cdb_i = cdb_i`, `acd_i * cd_i = acd_i` and `D(cd_i) = m_i`
  required by Figure 3, Figure 4, and associativity);
* Lemma 4 (`lem:nonrep`, `main.tex:368-375`, sharp repair for `1 ≤ n`): `sn_not_representable`;
* Counterexample for `n = 0`: `sn_zero_representable` constructs an explicit 9-element
  representation of `S_0` over `Fin 9`;
* Counterexample for the literal table of `main.tex:324-337` omitting the three products:
  `not_hasWinningStrategy_snLiteral` proves Abelard wins `Γ_4(S_n^lit)` (hence `Γ_n(S_n^lit)` for
  all `n ≥ 4`).

## Main definitions

* `Papers.arxiv_2106_02709.Sn`: underlying carrier of `S_n` (`N = 2n + 1`, `12N + 3` elements).
* `Papers.arxiv_2106_02709.nextIdx`, `prevIdx`: cyclic successor and predecessor modulo `2n + 1`.
* `Papers.arxiv_2106_02709.snDom`, `snRan`, `snComp`: domain, range, and composition of `S_n`.
* `Papers.arxiv_2106_02709.SnLiteral`: wrapper carrying the literal composition table of
  `main.tex:324-337` with the three omitted products set to `0`.

## Main results

* `Papers.arxiv_2106_02709.sn_not_representable`: sharp Lemma 4 (`1 ≤ n`).
* `Papers.arxiv_2106_02709.sn_zero_representable`: explicit representation of `S_0` on `Fin 9`.
* `Papers.arxiv_2106_02709.not_hasWinningStrategy_snLiteral`: Abelard wins `Γ_4(S_n^lit)` for
  every `n`.
-/

public section

namespace Papers.arxiv_2106_02709

open SetRel

/-! ### Cyclic Indexing Modulo `N = 2n + 1` -/

/-- Cyclic successor `i + 1 (mod 2n + 1)` on `Fin (2 * n + 1)`. -/
@[expose]
def nextIdx {n : ℕ} (i : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Underlying natural number value of `nextIdx`. -/
theorem nextIdx_val {n : ℕ} (i : Fin (2 * n + 1)) :
    (nextIdx i).1 = (i.1 + 1) % (2 * n + 1) := rfl

/-- Cyclic predecessor `i - 1 (mod 2n + 1)` on `Fin (2 * n + 1)`. -/
@[expose]
def prevIdx {n : ℕ} (i : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  ⟨(i.1 + 2 * n) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- `nextIdx` is a left inverse of `prevIdx`. -/
@[simp]
theorem nextIdx_prevIdx {n : ℕ} (i : Fin (2 * n + 1)) : nextIdx (prevIdx i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi : i.1 < 2 * n + 1 := i.2
  have h1 : ((i.1 + 2 * n) % (2 * n + 1) + 1) % (2 * n + 1) =
      (i.1 + (2 * n + 1)) % (2 * n + 1) := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- `prevIdx` is a left inverse of `nextIdx`. -/
@[simp]
theorem prevIdx_nextIdx {n : ℕ} (i : Fin (2 * n + 1)) : prevIdx (nextIdx i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi : i.1 < 2 * n + 1 := i.2
  have h1 : ((i.1 + 1) % (2 * n + 1) + 2 * n) % (2 * n + 1) =
      (i.1 + (2 * n + 1)) % (2 * n + 1) := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
    congr 2
    omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- `nextIdx` is injective. -/
theorem nextIdx_injective {n : ℕ} : Function.Injective (nextIdx (n := n)) :=
  Function.LeftInverse.injective prevIdx_nextIdx

/-- Forward cyclic distance `(j - i) mod (2n + 1)` from `i` to `j`. -/
@[expose]
def cycDist {n : ℕ} (i j : Fin (2 * n + 1)) : ℕ :=
  (j.1 + (2 * n + 1) - i.1) % (2 * n + 1)

private theorem cycDist_eq_ite {n : ℕ} (i j : Fin (2 * n + 1)) :
    cycDist i j = if i.1 ≤ j.1 then j.1 - i.1 else j.1 + (2 * n + 1) - i.1 := by
  have hi := i.2
  have hj := j.2
  unfold cycDist
  split_ifs with h
  · have h1 : j.1 + (2 * n + 1) - i.1 = (j.1 - i.1) + (2 * n + 1) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Cyclic distance is strictly less than `2n + 1`. -/
theorem cycDist_lt {n : ℕ} (i j : Fin (2 * n + 1)) : cycDist i j < 2 * n + 1 :=
  Nat.mod_lt _ (Nat.succ_pos _)

/-- `cycDist i j = 0 ↔ i = j`. -/
theorem cycDist_eq_zero_iff {n : ℕ} (i j : Fin (2 * n + 1)) : cycDist i j = 0 ↔ i = j := by
  rw [cycDist_eq_ite, Fin.ext_iff]
  have hi := i.2
  have hj := j.2
  split_ifs <;> omega

/-- Advancing `i` by `nextIdx` decreases nonzero cyclic distance to `j` by 1. -/
theorem cycDist_nextIdx_left {n : ℕ} (i j : Fin (2 * n + 1)) (h : i ≠ j) :
    cycDist (nextIdx i) j + 1 = cycDist i j := by
  have hne : i.1 ≠ j.1 := fun heq ↦ h (Fin.ext heq)
  rw [cycDist_eq_ite, cycDist_eq_ite]
  have hi := i.2
  have hj := j.2
  have hnext : (nextIdx i).1 = if i.1 + 1 < 2 * n + 1 then i.1 + 1 else 0 := by
    simp only [nextIdx]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : i.1 + 1 = 2 * n + 1 := by omega
      rw [heq, Nat.mod_self]
  rw [hnext]
  split_ifs <;> omega

/-- For distinct `i ≠ j` in `Fin (2n + 1)`, either `cycDist i j ≥ n + 1` or
`cycDist j i ≥ n + 1`. -/
theorem cycDist_dichotomy {n : ℕ} (i j : Fin (2 * n + 1)) (h : i ≠ j) :
    n + 1 ≤ cycDist i j ∨ n + 1 ≤ cycDist j i := by
  have hne : i.1 ≠ j.1 := fun heq ↦ h (Fin.ext heq)
  rw [cycDist_eq_ite, cycDist_eq_ite]
  have hi := i.2
  have hj := j.2
  split_ifs <;> omega

/-! ### The Structure `S_n` -/

/-- Underlying carrier of `S_n` (`main.tex:311, 317`, `N = 2n + 1`, `12N + 3` elements). -/
inductive Sn (n : ℕ) : Type
  /-- Absorbing zero element `0`. -/
  | zero
  /-- Left domain element `d`. -/
  | domD
  /-- Right range element `r`. -/
  | ranR
  /-- Middle domain-range element `m_i`. -/
  | m (i : Fin (2 * n + 1))
  /-- Upper domain-range element `ε_i`. -/
  | eps (i : Fin (2 * n + 1))
  /-- Middle loop `cd_i = c_i * d_i`. -/
  | cd (i : Fin (2 * n + 1))
  /-- Left-to-middle element `a_i`. -/
  | a (i : Fin (2 * n + 1))
  /-- Middle-to-right element `b_i`. -/
  | b (i : Fin (2 * n + 1))
  /-- Middle-to-upper element `c_i`. -/
  | c (i : Fin (2 * n + 1))
  /-- Upper-to-middle element `d_i`. -/
  | d (i : Fin (2 * n + 1))
  /-- Left-to-upper element `ac_i`. -/
  | ac (i : Fin (2 * n + 1))
  /-- Left-to-middle composite `acd_i`. -/
  | acd (i : Fin (2 * n + 1))
  /-- Middle-to-right composite `cdb_i`. -/
  | cdb (i : Fin (2 * n + 1))
  /-- Upper-to-right element `db_i`. -/
  | db (i : Fin (2 * n + 1))
  /-- Left-to-right element `ab_i`. -/
  | ab (i : Fin (2 * n + 1))
  deriving DecidableEq

/-- Domain operation `D` of `S_n` (`main.tex:315-320` and Fig. 3). -/
@[expose]
def snDom {n : ℕ} : Sn n → Sn n
  | .zero => .zero
  | .domD => .domD
  | .ranR => .ranR
  | .m i => .m i
  | .eps i => .eps i
  | .cd i => .m i
  | .a _ => .domD
  | .b i => .m i
  | .c i => .m i
  | .d i => .eps i
  | .ac _ => .domD
  | .acd _ => .domD
  | .cdb i => .m i
  | .db i => .eps i
  | .ab _ => .domD

/-- Range operation `R` of `S_n` (`main.tex:315-320` and Fig. 3). -/
@[expose]
def snRan {n : ℕ} : Sn n → Sn n
  | .zero => .zero
  | .domD => .domD
  | .ranR => .ranR
  | .m i => .m i
  | .eps i => .eps i
  | .cd i => .m i
  | .a i => .m i
  | .b _ => .ranR
  | .c i => .eps i
  | .d i => .m i
  | .ac i => .eps i
  | .acd i => .m i
  | .cdb _ => .ranR
  | .db _ => .ranR
  | .ab _ => .ranR

/-- Boolean predicate identifying the domain-range elements `{0, d, r, m_i, ε_i}` of `S_n`. -/
@[expose]
def snIsDR {n : ℕ} : Sn n → Bool
  | .zero => true
  | .domD => true
  | .ranR => true
  | .m _ => true
  | .eps _ => true
  | _ => false

/-- Composition operation `*` of `S_n` (`main.tex:324-337`, with the three associative products
`d_i * cdb_i = db_i`, `cd_i * cdb_i = cdb_i`, `acd_i * cd_i = acd_i` restored). -/
@[expose]
def snComp {n : ℕ} (x y : Sn n) : Sn n :=
  if x = .zero ∨ y = .zero then .zero
  else if snIsDR x then if x = snDom y then y else .zero
  else if snIsDR y then if y = snRan x then x else .zero
  else
    match x, y with
    | .d i, .c j => if i = j then .eps i else .zero
    | .c i, .d j => if i = j then .cd i else .zero
    | .cd i, .cd j => if i = j then .cd i else .zero
    | .a i, .cdb j => if i = j then .ab (nextIdx i) else .zero
    | .acd i, .cdb j => if i = j then .ab (nextIdx i) else .zero
    | .ac i, .db j => if i = j then .ab (nextIdx i) else .zero
    | .acd i, .b j => if i = j then .ab (nextIdx i) else .zero
    | .cd i, .c j => if i = j then .c i else .zero
    | .d i, .cd j => if i = j then .d i else .zero
    | .a i, .b j => if i = j then .ab i else .zero
    | .a i, .c j => if i = j then .ac i else .zero
    | .a i, .cd j => if i = j then .acd i else .zero
    | .c i, .db j => if i = j then .cdb i else .zero
    | .d i, .b j => if i = j then .db i else .zero
    | .ac i, .d j => if i = j then .acd i else .zero
    | .acd i, .c j => if i = j then .ac i else .zero
    | .cd i, .b j => if i = j then .cdb i else .zero
    | .d i, .cdb j => if i = j then .db i else .zero
    | .cd i, .cdb j => if i = j then .cdb i else .zero
    | .acd i, .cd j => if i = j then .acd i else .zero
    | _, _ => .zero

/-- The `{D, R, *}`-structure on `Sn n`. -/
instance {n : ℕ} : drLang.Structure (Sn n) :=
  drStructureOf snDom snRan snComp

/-- Evaluation of `drDom` on `Sn n`. -/
theorem drDom_sn {n : ℕ} (x : Sn n) : drDom x = snDom x := by rfl

/-- Evaluation of `drRan` on `Sn n`. -/
theorem drRan_sn {n : ℕ} (x : Sn n) : drRan x = snRan x := by rfl

/-- Evaluation of `drComp` on `Sn n`. -/
theorem drComp_sn {n : ℕ} (x y : Sn n) : drComp x y = snComp x y := by rfl

/-- `snIsDR` on `.zero`. -/
@[simp] theorem snIsDR_zero {n : ℕ} : snIsDR (Sn.zero : Sn n) = true := rfl
/-- `snIsDR` on `.domD`. -/
@[simp] theorem snIsDR_domD {n : ℕ} : snIsDR (Sn.domD : Sn n) = true := rfl
/-- `snIsDR` on `.ranR`. -/
@[simp] theorem snIsDR_ranR {n : ℕ} : snIsDR (Sn.ranR : Sn n) = true := rfl
/-- `snIsDR` on `.m i`. -/
@[simp] theorem snIsDR_m {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.m i) = true := rfl
/-- `snIsDR` on `.eps i`. -/
@[simp] theorem snIsDR_eps {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.eps i) = true := rfl
/-- `snIsDR` on `.cd i`. -/
@[simp] theorem snIsDR_cd {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.cd i) = false := rfl
/-- `snIsDR` on `.a i`. -/
@[simp] theorem snIsDR_a {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.a i) = false := rfl
/-- `snIsDR` on `.b i`. -/
@[simp] theorem snIsDR_b {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.b i) = false := rfl
/-- `snIsDR` on `.c i`. -/
@[simp] theorem snIsDR_c {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.c i) = false := rfl
/-- `snIsDR` on `.d i`. -/
@[simp] theorem snIsDR_d {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.d i) = false := rfl
/-- `snIsDR` on `.ac i`. -/
@[simp] theorem snIsDR_ac {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.ac i) = false := rfl
/-- `snIsDR` on `.acd i`. -/
@[simp] theorem snIsDR_acd {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.acd i) = false := rfl
/-- `snIsDR` on `.cdb i`. -/
@[simp] theorem snIsDR_cdb {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.cdb i) = false := rfl
/-- `snIsDR` on `.db i`. -/
@[simp] theorem snIsDR_db {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.db i) = false := rfl
/-- `snIsDR` on `.ab i`. -/
@[simp] theorem snIsDR_ab {n : ℕ} (i : Fin (2 * n + 1)) : snIsDR (Sn.ab i) = false := rfl

/-- Left zero absorption for `snComp`. -/
@[simp] theorem snComp_zero_left {n : ℕ} (y : Sn n) : snComp .zero y = .zero := by
  simp [snComp]

/-- Right zero absorption for `snComp`. -/
@[simp] theorem snComp_zero_right {n : ℕ} (x : Sn n) : snComp x .zero = .zero := by
  simp [snComp]

/-- Left domain-range multiplication rule for `snComp`. -/
theorem snComp_of_isDR_left {n : ℕ} {x y : Sn n} (hx0 : x ≠ .zero) (hy0 : y ≠ .zero)
    (hx : snIsDR x = true) : snComp x y = if x = snDom y then y else .zero := by
  simp [snComp, hx0, hy0, hx]

/-- Right domain-range multiplication rule for `snComp`. -/
theorem snComp_of_isDR_right {n : ℕ} {x y : Sn n} (hx0 : x ≠ .zero) (hy0 : y ≠ .zero)
    (hx : snIsDR x = false) (hy : snIsDR y = true) :
    snComp x y = if y = snRan x then x else .zero := by
  simp [snComp, hx0, hy0, hx, hy]

/-- Non-zero left domain-range composition forces `x = snDom y` and `snComp x y = y`. -/
theorem snComp_eq_of_isDR_left_ne_zero {n : ℕ} {x y : Sn n} (hx : snIsDR x = true)
    (h : snComp x y ≠ .zero) : x = snDom y ∧ snComp x y = y := by
  have hx0 : x ≠ .zero := fun h0 ↦ h (by rw [h0, snComp_zero_left])
  have hy0 : y ≠ .zero := fun h0 ↦ h (by rw [h0, snComp_zero_right])
  rw [snComp_of_isDR_left hx0 hy0 hx] at h ⊢
  split_ifs at h with hdom
  · exact ⟨hdom, by simp [hdom]⟩
  · exact (h rfl).elim

/-- Non-zero right domain-range composition forces `y = snRan x` and `snComp x y = x`. -/
theorem snComp_eq_of_isDR_right_ne_zero {n : ℕ} {x y : Sn n} (hx : snIsDR x = false)
    (hy : snIsDR y = true) (h : snComp x y ≠ .zero) : y = snRan x ∧ snComp x y = x := by
  have hx0 : x ≠ .zero := fun h0 ↦ h (by rw [h0, snComp_zero_left])
  have hy0 : y ≠ .zero := fun h0 ↦ h (by rw [h0, snComp_zero_right])
  rw [snComp_of_isDR_right hx0 hy0 hx hy] at h ⊢
  split_ifs at h with hran
  · exact ⟨hran, by simp [hran]⟩
  · exact (h rfl).elim

/-- `snComp (d i) (c i) = eps i`. -/
@[simp] theorem snComp_d_c {n : ℕ} (i : Fin (2 * n + 1)) : snComp (Sn.d i) (Sn.c i) = .eps i := by
  simp [snComp]
/-- `snComp (c i) (d i) = cd i`. -/
@[simp] theorem snComp_c_d {n : ℕ} (i : Fin (2 * n + 1)) : snComp (Sn.c i) (Sn.d i) = .cd i := by
  simp [snComp]
/-- `snComp (cd i) (cd i) = cd i`. -/
@[simp] theorem snComp_cd_cd {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.cd i) (Sn.cd i) = .cd i := by simp [snComp]
/-- `snComp (a i) (cdb i) = ab (nextIdx i)`. -/
@[simp] theorem snComp_a_cdb {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.a i) (Sn.cdb i) = .ab (nextIdx i) := by simp [snComp]
/-- `snComp (acd i) (cdb i) = ab (nextIdx i)`. -/
@[simp] theorem snComp_acd_cdb {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.acd i) (Sn.cdb i) = .ab (nextIdx i) := by simp [snComp]
/-- `snComp (ac i) (db i) = ab (nextIdx i)`. -/
@[simp] theorem snComp_ac_db {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.ac i) (Sn.db i) = .ab (nextIdx i) := by simp [snComp]
/-- `snComp (acd i) (b i) = ab (nextIdx i)`. -/
@[simp] theorem snComp_acd_b {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.acd i) (Sn.b i) = .ab (nextIdx i) := by simp [snComp]
/-- `snComp (cd i) (c i) = c i`. -/
@[simp] theorem snComp_cd_c {n : ℕ} (i : Fin (2 * n + 1)) : snComp (Sn.cd i) (Sn.c i) = .c i := by
  simp [snComp]
/-- `snComp (d i) (cd i) = d i`. -/
@[simp] theorem snComp_d_cd {n : ℕ} (i : Fin (2 * n + 1)) : snComp (Sn.d i) (Sn.cd i) = .d i := by
  simp [snComp]
/-- `snComp (a i) (b i) = ab i`. -/
@[simp] theorem snComp_a_b {n : ℕ} (i : Fin (2 * n + 1)) : snComp (Sn.a i) (Sn.b i) = .ab i := by
  simp [snComp]
/-- `snComp (a i) (c i) = ac i`. -/
@[simp] theorem snComp_a_c {n : ℕ} (i : Fin (2 * n + 1)) : snComp (Sn.a i) (Sn.c i) = .ac i := by
  simp [snComp]
/-- `snComp (a i) (cd i) = acd i`. -/
@[simp] theorem snComp_a_cd {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.a i) (Sn.cd i) = .acd i := by simp [snComp]
/-- `snComp (c i) (db i) = cdb i`. -/
@[simp] theorem snComp_c_db {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.c i) (Sn.db i) = .cdb i := by simp [snComp]
/-- `snComp (d i) (b i) = db i`. -/
@[simp] theorem snComp_d_b {n : ℕ} (i : Fin (2 * n + 1)) : snComp (Sn.d i) (Sn.b i) = .db i := by
  simp [snComp]
/-- `snComp (ac i) (d i) = acd i`. -/
@[simp] theorem snComp_ac_d {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.ac i) (Sn.d i) = .acd i := by simp [snComp]
/-- `snComp (acd i) (c i) = ac i`. -/
@[simp] theorem snComp_acd_c {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.acd i) (Sn.c i) = .ac i := by simp [snComp]
/-- `snComp (cd i) (b i) = cdb i`. -/
@[simp] theorem snComp_cd_b {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.cd i) (Sn.b i) = .cdb i := by simp [snComp]
/-- `snComp (d i) (cdb i) = db i`. -/
@[simp] theorem snComp_d_cdb {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.d i) (Sn.cdb i) = .db i := by simp [snComp]
/-- `snComp (cd i) (cdb i) = cdb i`. -/
@[simp] theorem snComp_cd_cdb {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.cd i) (Sn.cdb i) = .cdb i := by simp [snComp]
/-- `snComp (acd i) (cd i) = acd i`. -/
@[simp] theorem snComp_acd_cd {n : ℕ} (i : Fin (2 * n + 1)) :
    snComp (Sn.acd i) (Sn.cd i) = .acd i := by simp [snComp]

/-- Exhaustive classification of the 20 non-zero non-DR × non-DR compositions in `Sn n`. -/
theorem snComp_nonDR_ne_zero_cases {n : ℕ} {a b : Sn n}
    (ha : snIsDR a = false) (hb : snIsDR b = false) (h : drComp a b ≠ .zero) :
    (∃ i, a = .cd i ∧ b = .cd i) ∨
    (∃ i, a = .cd i ∧ b = .b i) ∨
    (∃ i, a = .cd i ∧ b = .c i) ∨
    (∃ i, a = .cd i ∧ b = .cdb i) ∨
    (∃ i, a = .a i ∧ b = .cd i) ∨
    (∃ i, a = .a i ∧ b = .b i) ∨
    (∃ i, a = .a i ∧ b = .c i) ∨
    (∃ i, a = .a i ∧ b = .cdb i) ∨
    (∃ i, a = .c i ∧ b = .d i) ∨
    (∃ i, a = .c i ∧ b = .db i) ∨
    (∃ i, a = .d i ∧ b = .cd i) ∨
    (∃ i, a = .d i ∧ b = .b i) ∨
    (∃ i, a = .d i ∧ b = .c i) ∨
    (∃ i, a = .d i ∧ b = .cdb i) ∨
    (∃ i, a = .ac i ∧ b = .d i) ∨
    (∃ i, a = .ac i ∧ b = .db i) ∨
    (∃ i, a = .acd i ∧ b = .cd i) ∨
    (∃ i, a = .acd i ∧ b = .b i) ∨
    (∃ i, a = .acd i ∧ b = .c i) ∨
    (∃ i, a = .acd i ∧ b = .cdb i) := by
  cases a <;> cases b <;>
    simp only [snIsDR, Bool.true_eq_false] at ha hb <;>
    try (exfalso; apply h; simp only [drComp_sn, snComp, snIsDR, Bool.false_eq_true, ↓reduceIte,
      or_self, reduceCtorEq]; done)
  all_goals
    simp only [drComp_sn, snComp, snIsDR, Bool.false_eq_true, ↓reduceIte, or_self,
      reduceCtorEq] at h
    split_ifs at h with hij
    on_goal 2 => exact (h rfl).elim
    subst hij
    rename_i i
  · exact .inl ⟨i, rfl, rfl⟩
  · exact .inr (.inl ⟨i, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨i, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl⟩)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl⟩))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl⟩)))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl⟩))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl⟩)))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inl ⟨i, rfl, rfl⟩))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inl ⟨i, rfl, rfl⟩)))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩))))))))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr ⟨i, rfl, rfl⟩))))))))))))))))))

/-- Characterization of domain-range elements of `Sn n`. -/
theorem snIsDR_iff {n : ℕ} (x : Sn n) :
    snIsDR x = true ↔ ∃ t : Sn n, drDom t = x ∨ drRan t = x := by
  constructor
  · intro hx
    cases x with
    | zero => exact ⟨.zero, .inl rfl⟩
    | domD => exact ⟨.domD, .inl rfl⟩
    | ranR => exact ⟨.ranR, .inl rfl⟩
    | m i => exact ⟨.m i, .inl rfl⟩
    | eps i => exact ⟨.eps i, .inl rfl⟩
    | _ => simp [snIsDR] at hx
  · rintro ⟨t, ht | ht⟩ <;> cases t <;> subst ht <;> rfl

/-- `Sn n` satisfies `x * y ≠ 0 → D(x * y) = D(x) ∧ R(x * y) = R(y) ∧ R(x) = D(y)`. -/
theorem snComp_dr_of_ne_zero {n : ℕ} {x y : Sn n} (h : snComp x y ≠ .zero) :
    snDom (snComp x y) = snDom x ∧ snRan (snComp x y) = snRan y ∧ snRan x = snDom y := by
  unfold snComp at h ⊢
  split_ifs at h ⊢ with h0 hxDR hxdom hyDR hyran
  · exact (h rfl).elim
  · have hx : snDom x = x ∧ snRan x = x := by
      cases x <;> simp [snIsDR, snDom, snRan] at hxDR ⊢
    exact ⟨by rw [hx.1, hxdom], rfl, by rw [hx.2, hxdom]⟩
  · exact (h rfl).elim
  · have hy : snDom y = y ∧ snRan y = y := by
      cases y <;> simp [snIsDR, snDom, snRan] at hyDR ⊢
    exact ⟨rfl, by rw [hy.2, hyran], by rw [hy.1, hyran]⟩
  · exact (h rfl).elim
  · cases x <;> cases y <;>
      simp only [snDom, snRan] at h ⊢ <;>
      try (exact (h rfl).elim)
    all_goals
      split_ifs at h ⊢ with hij
      · subst hij; exact ⟨rfl, rfl, rfl⟩
      · exact (h rfl).elim

/-! ### Lemma 4 (`lem:nonrep`, Sharp Repair for `1 ≤ n`) -/

/-- Core refinement step `ab_i ≼ ab_{i+1}` in `S_n` (`main.tex:374`). -/
theorem sn_ab_demonicRefines_next {n : ℕ} (i : Fin (2 * n + 1)) :
    DemonicRefines (Sn.ab i) (Sn.ab (nextIdx i)) := by
  have hm_cd : DemonicRefines (Sn.m i) (Sn.cd i) := by
    apply DemonicRefines.base
    refine DemonicRefinesBase.intro (Sn.d i) (Sn.c i) ?_ ?_ ?_
    · simp [snComp, snIsDR, snDom]
    · simp [snComp, snIsDR, snDom, snRan]
    · simp [snComp, snIsDR, snDom]
  have h1 : drComp (drComp (Sn.a i) (Sn.m i)) (Sn.b i) = Sn.ab i := by
    simp [snComp, snIsDR, snRan]
  have h2 : drComp (drComp (Sn.a i) (Sn.cd i)) (Sn.b i) = Sn.ab (nextIdx i) := by
    simp [snComp, snIsDR]
  rw [← h1, ← h2]
  exact DemonicRefines.comp (Sn.a i) (Sn.b i) hm_cd

private theorem sn_ab_demonicRefines_iter_succ {n : ℕ} (k : ℕ) (i : Fin (2 * n + 1)) :
    DemonicRefines (Sn.ab i)
      (Sn.ab ⟨(i.1 + (k + 1)) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  induction k generalizing i with
  | zero => exact sn_ab_demonicRefines_next i
  | succ k ih =>
    refine DemonicRefines.trans (sn_ab_demonicRefines_next i) ?_
    have hnext := ih (nextIdx i)
    have heq : (⟨((nextIdx i).1 + (k + 1)) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
        Fin (2 * n + 1)) =
      ⟨(i.1 + (k + 1 + 1)) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
      ext
      simp only [nextIdx]
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rwa [heq] at hnext

/-- Lemma 4 (`lem:nonrep`, `main.tex:368-375`, sharp repair with `1 ≤ n`): for every `n ≥ 1`,
`S_n` is not `{D, R, *}`-representable because `ab_0 ≼ ab_1 ≼ ab_0` with `ab_0 ≠ ab_1`. -/
theorem sn_not_representable {n : ℕ} (hn : 1 ≤ n) : ¬ DRRepresentable (Sn n) := by
  let i0 : Fin (2 * n + 1) := ⟨0, by omega⟩
  let i1 : Fin (2 * n + 1) := ⟨1, by omega⟩
  have h01 : DemonicRefines (Sn.ab i0) (Sn.ab i1) := by
    have h := sn_ab_demonicRefines_iter_succ (n := n) 0 i0
    have heq : (⟨(i0.1 + 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (2 * n + 1)) =
        i1 := Fin.ext (by simp [i0, i1, Nat.mod_eq_of_lt (show 1 < 2 * n + 1 by omega)])
    rwa [heq] at h
  have h10 : DemonicRefines (Sn.ab i1) (Sn.ab i0) := by
    have h := sn_ab_demonicRefines_iter_succ (n := n) (2 * n - 1) i1
    have heq : (⟨(i1.1 + (2 * n - 1 + 1)) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ :
        Fin (2 * n + 1)) = i0 := by
      ext
      simp only [i0, i1]
      have hadd : 1 + (2 * n - 1 + 1) = 2 * n + 1 := by omega
      rw [hadd, Nat.mod_self]
    rwa [heq] at h
  have hne : Sn.ab i0 ≠ Sn.ab i1 := by
    intro h
    have hi : i0 = i1 := Sn.ab.inj h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val hi
    omega
  exact not_representable_of_demonicRefines_cycle hne h01 h10

/-! ### Case-1 Counterexample #1: `S_0` Is Representable Over `Fin 9` -/

/-- Explicit binary-relation assignment on `Fin 9` representing `S_0` (`D = {0,1}`,
`M = {2,3,4,5}`, `E = {6}`, `R = {7,8}`). -/
private def rep0Fun : Sn 0 → SetRel (Fin 9) (Fin 9)
  | .zero => ∅
  | .domD => {(x, y) | x = y ∧ x.1 < 2}
  | .ranR => {(x, y) | x = y ∧ 7 ≤ x.1}
  | .m _ => {(x, y) | x = y ∧ 2 ≤ x.1 ∧ x.1 < 6}
  | .eps _ => {(x, y) | x = y ∧ x.1 = 6}
  | .cd _ => {(x, y) | (2 ≤ x.1 ∧ x.1 < 6) ∧ (2 ≤ y.1 ∧ y.1 < 6)}
  | .c _ => {(x, y) | (2 ≤ x.1 ∧ x.1 < 6) ∧ y.1 = 6}
  | .d _ => {(x, y) | x.1 = 6 ∧ (2 ≤ y.1 ∧ y.1 < 6)}
  | .ac _ => {(x, y) | x.1 < 2 ∧ y.1 = 6}
  | .db _ => {(x, y) | x.1 = 6 ∧ 7 ≤ y.1}
  | .acd _ => {(x, y) | x.1 < 2 ∧ (2 ≤ y.1 ∧ y.1 < 6)}
  | .cdb _ => {(x, y) | (2 ≤ x.1 ∧ x.1 < 6) ∧ 7 ≤ y.1}
  | .ab _ => {(x, y) | x.1 < 2 ∧ 7 ≤ y.1}
  | .a _ => {(x, y) | (x.1 = 0 ∧ (y.1 = 2 ∨ y.1 = 3)) ∨ (x.1 = 1 ∧ (y.1 = 4 ∨ y.1 = 5))}
  | .b _ => {(x, y) | ((x.1 = 2 ∨ x.1 = 4) ∧ y.1 = 7) ∨ ((x.1 = 3 ∨ x.1 = 5) ∧ y.1 = 8)}

private theorem rep0Fun_map_dom (s : Sn 0) : rep0Fun (drDom s) = relDom (rep0Fun s) := by
  cases s with
  | zero => exact relDom_empty.symm
  | domD =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, x, rfl, hx⟩, fun ⟨hxy, _, _, hx⟩ ↦ ⟨hxy, hx⟩⟩
  | ranR =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, x, rfl, hx⟩, fun ⟨hxy, _, _, hx⟩ ↦ ⟨hxy, hx⟩⟩
  | m _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, x, rfl, hx⟩, fun ⟨hxy, _, _, hx⟩ ↦ ⟨hxy, hx⟩⟩
  | eps _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, x, rfl, hx⟩, fun ⟨hxy, _, _, hx⟩ ↦ ⟨hxy, hx⟩⟩
  | cd _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]; simp only [drDom_sn, snDom, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, (2 : Fin 9), hx, by decide⟩,
      fun ⟨hxy, _, hx, _⟩ ↦ ⟨hxy, hx⟩⟩
  | c _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]; simp only [drDom_sn, snDom, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, (6 : Fin 9), hx, rfl⟩, fun ⟨hxy, _, hx, _⟩ ↦ ⟨hxy, hx⟩⟩
  | d _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]; simp only [drDom_sn, snDom, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, (2 : Fin 9), hx, by decide⟩,
      fun ⟨hxy, _, hx, _⟩ ↦ ⟨hxy, hx⟩⟩
  | ac _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]; simp only [drDom_sn, snDom, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, (6 : Fin 9), hx, rfl⟩, fun ⟨hxy, _, hx, _⟩ ↦ ⟨hxy, hx⟩⟩
  | db _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]; simp only [drDom_sn, snDom, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, (7 : Fin 9), hx, by decide⟩,
      fun ⟨hxy, _, hx, _⟩ ↦ ⟨hxy, hx⟩⟩
  | acd _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]; simp only [drDom_sn, snDom, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, (2 : Fin 9), hx, by decide⟩,
      fun ⟨hxy, _, hx, _⟩ ↦ ⟨hxy, hx⟩⟩
  | cdb _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]; simp only [drDom_sn, snDom, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, (7 : Fin 9), hx, by decide⟩,
      fun ⟨hxy, _, hx, _⟩ ↦ ⟨hxy, hx⟩⟩
  | ab _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]; simp only [drDom_sn, snDom, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxy, hx⟩ ↦ ⟨hxy, (7 : Fin 9), hx, by decide⟩,
      fun ⟨hxy, _, hx, _⟩ ↦ ⟨hxy, hx⟩⟩
  | a _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]; simp only [drDom_sn, snDom, rep0Fun, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxy, hx⟩
      have h01 : x.1 = 0 ∨ x.1 = 1 := by omega
      rcases h01 with h0 | h1
      · exact ⟨hxy, (2 : Fin 9), .inl ⟨h0, .inl rfl⟩⟩
      · exact ⟨hxy, (4 : Fin 9), .inr ⟨h1, .inl rfl⟩⟩
    · rintro ⟨hxy, _, ⟨h0, _⟩ | ⟨h1, _⟩⟩ <;> exact ⟨hxy, by omega⟩
  | b _ =>
    ext ⟨x, y⟩; rw [mem_relDom_iff]; simp only [drDom_sn, snDom, rep0Fun, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxy, hx1, hx2⟩
      have hcases : x.1 = 2 ∨ x.1 = 4 ∨ x.1 = 3 ∨ x.1 = 5 := by omega
      rcases hcases with h2 | h4 | h3 | h5
      · exact ⟨hxy, (7 : Fin 9), .inl ⟨.inl h2, rfl⟩⟩
      · exact ⟨hxy, (7 : Fin 9), .inl ⟨.inr h4, rfl⟩⟩
      · exact ⟨hxy, (8 : Fin 9), .inr ⟨.inl h3, rfl⟩⟩
      · exact ⟨hxy, (8 : Fin 9), .inr ⟨.inr h5, rfl⟩⟩
    · rintro ⟨hxy, _, ⟨h | h, _⟩ | ⟨h | h, _⟩⟩ <;> exact ⟨hxy, by omega, by omega⟩

private theorem rep0Fun_map_ran (s : Sn 0) : rep0Fun (drRan s) = relRan (rep0Fun s) := by
  cases s with
  | zero => exact relRan_empty.symm
  | domD =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, x, rfl, hx⟩, fun ⟨rfl, _, rfl, hz⟩ ↦ ⟨rfl, hz⟩⟩
  | ranR =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, x, rfl, hx⟩, fun ⟨rfl, _, rfl, hz⟩ ↦ ⟨rfl, hz⟩⟩
  | m _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, x, rfl, hx⟩, fun ⟨rfl, _, rfl, hz⟩ ↦ ⟨rfl, hz⟩⟩
  | eps _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, x, rfl, hx⟩, fun ⟨rfl, _, rfl, hz⟩ ↦ ⟨rfl, hz⟩⟩
  | cd _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, (2 : Fin 9), by decide, hx⟩,
      fun ⟨rfl, _, _, hy⟩ ↦ ⟨rfl, hy⟩⟩
  | c _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, (2 : Fin 9), by decide, hx⟩,
      fun ⟨rfl, _, _, hy⟩ ↦ ⟨rfl, hy⟩⟩
  | d _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, (6 : Fin 9), rfl, hx⟩, fun ⟨rfl, _, _, hy⟩ ↦ ⟨rfl, hy⟩⟩
  | ac _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, (0 : Fin 9), by decide, hx⟩, fun ⟨rfl, _, _, hy⟩ ↦ ⟨rfl, hy⟩⟩
  | db _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, (6 : Fin 9), rfl, hx⟩, fun ⟨rfl, _, _, hy⟩ ↦ ⟨rfl, hy⟩⟩
  | acd _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, (0 : Fin 9), by decide, hx⟩, fun ⟨rfl, _, _, hy⟩ ↦ ⟨rfl, hy⟩⟩
  | cdb _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, (2 : Fin 9), by decide, hx⟩,
      fun ⟨rfl, _, _, hy⟩ ↦ ⟨rfl, hy⟩⟩
  | ab _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, hx⟩ ↦ ⟨rfl, (0 : Fin 9), by decide, hx⟩, fun ⟨rfl, _, _, hy⟩ ↦ ⟨rfl, hy⟩⟩
  | a _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, hx1, hx2⟩
      have hcases : x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 5 := by omega
      rcases hcases with h2 | h3 | h4 | h5
      · exact ⟨rfl, (0 : Fin 9), .inl ⟨rfl, .inl h2⟩⟩
      · exact ⟨rfl, (0 : Fin 9), .inl ⟨rfl, .inr h3⟩⟩
      · exact ⟨rfl, (1 : Fin 9), .inr ⟨rfl, .inl h4⟩⟩
      · exact ⟨rfl, (1 : Fin 9), .inr ⟨rfl, .inr h5⟩⟩
    · rintro ⟨rfl, _, ⟨_, h | h⟩ | ⟨_, h | h⟩⟩ <;> exact ⟨rfl, by omega, by omega⟩
  | b _ =>
    ext ⟨x, y⟩; rw [mem_relRan_iff]; simp only [drRan_sn, snRan, rep0Fun, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, hx⟩
      have h78 : x.1 = 7 ∨ x.1 = 8 := by omega
      rcases h78 with h7 | h8
      · exact ⟨rfl, (2 : Fin 9), .inl ⟨.inl rfl, h7⟩⟩
      · exact ⟨rfl, (3 : Fin 9), .inr ⟨.inl rfl, h8⟩⟩
    · rintro ⟨rfl, _, ⟨_, h7⟩ | ⟨_, h8⟩⟩ <;> exact ⟨rfl, by omega⟩

private theorem relDComp_eq_empty_of_ran_dom_disjoint {X : Type*} {P Q : SetRel X X}
    (h : ∀ y : X, (y, y) ∈ relRan P → (y, y) ∈ relDom Q → False) : relDComp P Q = ∅ := by
  ext ⟨x, z⟩
  simp only [Set.mem_empty_iff_false, iff_false, mem_relDComp_iff]
  rintro ⟨⟨y, hxy, hyz⟩, _⟩
  exact h y (mem_relRan_diag_iff.mpr ⟨x, hxy⟩) (mem_relDom_diag_iff.mpr ⟨z, hyz⟩)

private theorem relDComp_eq_comp_of_ran_eq_dom {X : Type*} {P Q : SetRel X X}
    (h : relRan P = relDom Q) : relDComp P Q = P ○ Q := by
  ext ⟨x, z⟩
  rw [mem_relDComp_iff, SetRel.mem_comp]
  refine ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, fun y hxy ↦ ?_⟩⟩
  have hy : (y, y) ∈ relRan P := mem_relRan_diag_iff.mpr ⟨x, hxy⟩
  rw [h, mem_relDom_diag_iff] at hy
  exact hy

private theorem rep0Fun_ran_dom_disjoint {s t : Sn 0} (h : snRan s ≠ snDom t) :
    ∀ y : Fin 9, (y, y) ∈ relRan (rep0Fun s) → (y, y) ∈ relDom (rep0Fun t) → False := by
  intro y h1 h2
  rw [← rep0Fun_map_ran, drRan_sn] at h1
  rw [← rep0Fun_map_dom, drDom_sn] at h2
  have hfin1 : ∀ i : Fin 1, i = 0 := fun i ↦ Fin.ext (by omega)
  have hrange : ∀ u : Sn 0,
      (u = .zero ∨ u = .domD ∨ u = .ranR ∨ u = .m 0 ∨ u = .eps 0) →
      (y, y) ∈ rep0Fun u →
      (u = .domD ∧ y.1 < 2) ∨ (u = .ranR ∧ 7 ≤ y.1) ∨
      (u = .m 0 ∧ 2 ≤ y.1 ∧ y.1 < 6) ∨ (u = .eps 0 ∧ y.1 = 6) := by
    rintro u (rfl | rfl | rfl | rfl | rfl) hy
    · exact False.elim hy
    · exact .inl ⟨rfl, hy.2⟩
    · exact .inr (.inl ⟨rfl, hy.2⟩)
    · exact .inr (.inr (.inl ⟨rfl, hy.2⟩))
    · exact .inr (.inr (.inr ⟨rfl, hy.2⟩))
  have hs_mem : snRan s = .zero ∨ snRan s = .domD ∨ snRan s = .ranR ∨
      snRan s = .m 0 ∨ snRan s = .eps 0 := by
    cases s <;> simp [snRan, hfin1]
  have ht_mem : snDom t = .zero ∨ snDom t = .domD ∨ snDom t = .ranR ∨
      snDom t = .m 0 ∨ snDom t = .eps 0 := by
    cases t <;> simp [snDom, hfin1]
  rcases hrange _ hs_mem h1 with ⟨hs, h1'⟩ | ⟨hs, h1'⟩ | ⟨hs, h1'⟩ | ⟨hs, h1'⟩ <;>
    rcases hrange _ ht_mem h2 with ⟨ht, h2'⟩ | ⟨ht, h2'⟩ | ⟨ht, h2'⟩ | ⟨ht, h2'⟩ <;>
    first | (exact h (hs.trans ht.symm)) | omega

private theorem rep0Fun_map_comp (s t : Sn 0) :
    rep0Fun (drComp s t) = relDComp (rep0Fun s) (rep0Fun t) := by
  by_cases hne : snRan s ≠ snDom t
  · have hzero : drComp s t = Sn.zero := by
      by_contra h
      exact hne (snComp_dr_of_ne_zero h).2.2
    rw [hzero]
    exact (relDComp_eq_empty_of_ran_dom_disjoint (rep0Fun_ran_dom_disjoint hne)).symm
  · push Not at hne
    have hcomp_eq : relDComp (rep0Fun s) (rep0Fun t) = rep0Fun s ○ rep0Fun t := by
      apply relDComp_eq_comp_of_ran_eq_dom
      rw [← rep0Fun_map_ran, ← rep0Fun_map_dom, drRan_sn, drDom_sn, hne]
    rw [hcomp_eq]
    by_cases hs0 : s = .zero
    · subst hs0; simp [snComp, rep0Fun]
    by_cases ht0 : t = .zero
    · subst ht0; simp [snComp, rep0Fun]
    by_cases hsDR : snIsDR s = true
    · have hds : drDom t = s := by
        cases s <;> simp only [snIsDR, snRan, drDom_sn, Bool.false_eq_true] at hsDR hne ⊢
        all_goals exact hne.symm
      have hprod : drComp s t = t := by
        simp only [drComp_sn, snComp, hs0, ht0, or_self, ↓reduceIte, hsDR, ← drDom_sn, hds]
      rw [hprod, ← hds, rep0Fun_map_dom, relDom_comp_self]
    by_cases htDR : snIsDR t = true
    · have hrt : drRan s = t := by
        cases t <;> simp only [snIsDR, snDom, drRan_sn, Bool.false_eq_true] at htDR hne ⊢
        all_goals exact hne
      have hprod : drComp s t = s := by
        simp only [drComp_sn, snComp, hs0, ht0, or_self, ↓reduceIte, hsDR, htDR,
          Bool.false_eq_true, ← drRan_sn, hrt]
      rw [hprod, ← hrt, rep0Fun_map_ran, comp_relRan_self]
    -- Remaining 20 non-DR compatible pairs (with `i = j = 0 : Fin 1`).
    have hfin1 : ∀ i : Fin 1, i = 0 := fun i ↦ Fin.ext (by omega)
    cases s <;> cases t <;>
      simp only [snRan, snDom, snIsDR, not_true_eq_false, reduceCtorEq] at hne hsDR htDR <;>
      simp only [drComp_sn, snComp, snIsDR, Bool.false_eq_true, ↓reduceIte, or_self,
        reduceCtorEq, hfin1, rep0Fun] <;>
      ext ⟨x, z⟩ <;> simp only [SetRel.mem_comp, Set.mem_ofPred_eq]
    -- 1. cd * cd = cd
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(2 : Fin 9), ⟨hx, by decide⟩, ⟨by decide, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 2. cd * b = cdb
    · constructor
      · rintro ⟨hx, hz⟩
        have h78 : z.1 = 7 ∨ z.1 = 8 := by omega
        rcases h78 with h7 | h8
        · exact ⟨(2 : Fin 9), ⟨hx, by decide⟩, .inl ⟨.inl rfl, h7⟩⟩
        · exact ⟨(3 : Fin 9), ⟨hx, by decide⟩, .inr ⟨.inl rfl, h8⟩⟩
      · rintro ⟨_, ⟨hx, _⟩, ⟨_, h7⟩ | ⟨_, h8⟩⟩ <;> exact ⟨hx, by omega⟩
    -- 3. cd * c = c
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(2 : Fin 9), ⟨hx, by decide⟩, ⟨by decide, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 4. cd * cdb = cdb
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(2 : Fin 9), ⟨hx, by decide⟩, ⟨by decide, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 5. a * cd = acd
    · constructor
      · rintro ⟨hx, hz⟩
        have h01 : x.1 = 0 ∨ x.1 = 1 := by omega
        rcases h01 with h0 | h1
        · exact ⟨(2 : Fin 9), .inl ⟨h0, .inl rfl⟩, ⟨by decide, hz⟩⟩
        · exact ⟨(4 : Fin 9), .inr ⟨h1, .inl rfl⟩, ⟨by decide, hz⟩⟩
      · rintro ⟨_, ⟨h0, _⟩ | ⟨h1, _⟩, ⟨_, hz⟩⟩ <;> exact ⟨by omega, hz⟩
    -- 6. a * b = ab
    · constructor
      · rintro ⟨hx, hz⟩
        have h01 : x.1 = 0 ∨ x.1 = 1 := by omega
        have h78 : z.1 = 7 ∨ z.1 = 8 := by omega
        rcases h01 with h0 | h1 <;> rcases h78 with h7 | h8
        · exact ⟨(2 : Fin 9), .inl ⟨h0, .inl rfl⟩, .inl ⟨.inl rfl, h7⟩⟩
        · exact ⟨(3 : Fin 9), .inl ⟨h0, .inr rfl⟩, .inr ⟨.inl rfl, h8⟩⟩
        · exact ⟨(4 : Fin 9), .inr ⟨h1, .inl rfl⟩, .inl ⟨.inr rfl, h7⟩⟩
        · exact ⟨(5 : Fin 9), .inr ⟨h1, .inr rfl⟩, .inr ⟨.inr rfl, h8⟩⟩
      · rintro ⟨_, ⟨h0, _⟩ | ⟨h1, _⟩, ⟨_, h7⟩ | ⟨_, h8⟩⟩ <;> exact ⟨by omega, by omega⟩
    -- 7. a * c = ac
    · constructor
      · rintro ⟨hx, hz⟩
        have h01 : x.1 = 0 ∨ x.1 = 1 := by omega
        rcases h01 with h0 | h1
        · exact ⟨(2 : Fin 9), .inl ⟨h0, .inl rfl⟩, ⟨by decide, hz⟩⟩
        · exact ⟨(4 : Fin 9), .inr ⟨h1, .inl rfl⟩, ⟨by decide, hz⟩⟩
      · rintro ⟨_, ⟨h0, _⟩ | ⟨h1, _⟩, ⟨_, hz⟩⟩ <;> exact ⟨by omega, hz⟩
    -- 8. a * cdb = ab
    · constructor
      · rintro ⟨hx, hz⟩
        have h01 : x.1 = 0 ∨ x.1 = 1 := by omega
        rcases h01 with h0 | h1
        · exact ⟨(2 : Fin 9), .inl ⟨h0, .inl rfl⟩, ⟨by decide, hz⟩⟩
        · exact ⟨(4 : Fin 9), .inr ⟨h1, .inl rfl⟩, ⟨by decide, hz⟩⟩
      · rintro ⟨_, ⟨h0, _⟩ | ⟨h1, _⟩, ⟨_, hz⟩⟩ <;> exact ⟨by omega, hz⟩
    -- 9. c * d = cd
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(6 : Fin 9), ⟨hx, rfl⟩, ⟨rfl, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 10. c * db = cdb
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(6 : Fin 9), ⟨hx, rfl⟩, ⟨rfl, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 11. d * cd = d
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(2 : Fin 9), ⟨hx, by decide⟩, ⟨by decide, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 12. d * b = db
    · constructor
      · rintro ⟨hx, hz⟩
        have h78 : z.1 = 7 ∨ z.1 = 8 := by omega
        rcases h78 with h7 | h8
        · exact ⟨(2 : Fin 9), ⟨hx, by decide⟩, .inl ⟨.inl rfl, h7⟩⟩
        · exact ⟨(3 : Fin 9), ⟨hx, by decide⟩, .inr ⟨.inl rfl, h8⟩⟩
      · rintro ⟨_, ⟨hx, _⟩, ⟨_, h7⟩ | ⟨_, h8⟩⟩ <;> exact ⟨hx, by omega⟩
    -- 13. d * c = eps
    · exact ⟨fun ⟨hxz, hx⟩ ↦ ⟨(2 : Fin 9), ⟨hx, by decide⟩, ⟨by decide, hxz ▸ hx⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨Fin.ext (by omega), hx⟩⟩
    -- 14. d * cdb = db
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(2 : Fin 9), ⟨hx, by decide⟩, ⟨by decide, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 15. ac * d = acd
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(6 : Fin 9), ⟨hx, rfl⟩, ⟨rfl, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 16. ac * db = ab
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(6 : Fin 9), ⟨hx, rfl⟩, ⟨rfl, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 17. acd * cd = acd
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(2 : Fin 9), ⟨hx, by decide⟩, ⟨by decide, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 18. acd * b = ab
    · constructor
      · rintro ⟨hx, hz⟩
        have h78 : z.1 = 7 ∨ z.1 = 8 := by omega
        rcases h78 with h7 | h8
        · exact ⟨(2 : Fin 9), ⟨hx, by decide⟩, .inl ⟨.inl rfl, h7⟩⟩
        · exact ⟨(3 : Fin 9), ⟨hx, by decide⟩, .inr ⟨.inl rfl, h8⟩⟩
      · rintro ⟨_, ⟨hx, _⟩, ⟨_, h7⟩ | ⟨_, h8⟩⟩ <;> exact ⟨hx, by omega⟩
    -- 19. acd * c = ac
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(2 : Fin 9), ⟨hx, by decide⟩, ⟨by decide, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩
    -- 20. acd * cdb = ab
    · exact ⟨fun ⟨hx, hz⟩ ↦ ⟨(2 : Fin 9), ⟨hx, by decide⟩, ⟨by decide, hz⟩⟩,
        fun ⟨_, ⟨hx, _⟩, ⟨_, hz⟩⟩ ↦ ⟨hx, hz⟩⟩

private noncomputable def rep0Inv (R : SetRel (Fin 9) (Fin 9)) : Sn 0 := by
  classical
  exact
    if ((0 : Fin 9), (0 : Fin 9)) ∈ R then .domD
    else if ((7 : Fin 9), (7 : Fin 9)) ∈ R then .ranR
    else if ((6 : Fin 9), (6 : Fin 9)) ∈ R then .eps 0
    else if ((2 : Fin 9), (3 : Fin 9)) ∈ R then .cd 0
    else if ((2 : Fin 9), (2 : Fin 9)) ∈ R then .m 0
    else if ((2 : Fin 9), (6 : Fin 9)) ∈ R then .c 0
    else if ((6 : Fin 9), (2 : Fin 9)) ∈ R then .d 0
    else if ((0 : Fin 9), (6 : Fin 9)) ∈ R then .ac 0
    else if ((6 : Fin 9), (7 : Fin 9)) ∈ R then .db 0
    else if ((0 : Fin 9), (7 : Fin 9)) ∈ R then .ab 0
    else if ((0 : Fin 9), (4 : Fin 9)) ∈ R then .acd 0
    else if ((0 : Fin 9), (2 : Fin 9)) ∈ R then .a 0
    else if ((2 : Fin 9), (8 : Fin 9)) ∈ R then .cdb 0
    else if ((2 : Fin 9), (7 : Fin 9)) ∈ R then .b 0
    else .zero

private theorem rep0Inv_rep0Fun (s : Sn 0) : rep0Inv (rep0Fun s) = s := by
  have hfin1 : ∀ i : Fin 1, i = 0 := fun i ↦ Fin.ext (by omega)
  cases s <;> simp only [hfin1, rep0Inv, rep0Fun, Set.mem_ofPred_eq, Set.mem_empty_iff_false] <;>
    simp

private theorem rep0Fun_injective : Function.Injective rep0Fun :=
  Function.LeftInverse.injective rep0Inv_rep0Fun

/-- Case-1 counterexample for the `n = 0` boundary of Lemma `lem:nonrep` (`main.tex:309, 368-375`):
`S_0` admits an explicit faithful `{D, R, *}`-representation over `Fin 9`. -/
theorem sn_zero_representable : DRRepresentable (Sn 0) :=
  drRepresentable_iff.mpr ⟨Fin 9, ⟨{
    toFun := rep0Fun
    injective := rep0Fun_injective
    map_dom := rep0Fun_map_dom
    map_ran := rep0Fun_map_ran
    map_comp := rep0Fun_map_comp
  }⟩⟩

/-! ### Case-1 Counterexample #2: Literal Table of `main.tex:324-337` Fails Lemma `lem:ws` -/

/-- Wrapper type carrying the literal composition table of `main.tex:324-337`, where the three
omitted compositions `d_i * cdb_i`, `cd_i * cdb_i`, and `acd_i * cd_i` evaluate to `0`. -/
@[ext]
structure SnLiteral (n : ℕ) : Type where
  /-- Underlying element of `Sn n`. -/
  val : Sn n
  deriving DecidableEq

/-- Literal composition operation of `main.tex:324-337` (omitting `d_i * cdb_i`, `cd_i * cdb_i`,
and `acd_i * cd_i`, which therefore evaluate to `0`). -/
def snLiteralComp {n : ℕ} (x y : SnLiteral n) : SnLiteral n :=
  match x.val, y.val with
  | .d _, .cdb _ => ⟨.zero⟩
  | .cd _, .cdb _ => ⟨.zero⟩
  | .acd _, .cd _ => ⟨.zero⟩
  | u, v => ⟨snComp u v⟩

/-- The `{D, R, *}`-structure on `SnLiteral n`. -/
instance {n : ℕ} : drLang.Structure (SnLiteral n) :=
  drStructureOf (fun x ↦ ⟨snDom x.val⟩) (fun x ↦ ⟨snRan x.val⟩) snLiteralComp

private theorem not_survive_four_of_acd_zero {n : ℕ} {N : Network (SnLiteral n)}
    (x y : Fin N.size) (i0 : Fin (2 * n + 1))
    (hacd : ⟨Sn.acd i0⟩ ∈ N.top x y) (hzero : ⟨Sn.zero⟩ ∈ N.bot x y) :
    ¬ CanSurviveConservative 4 N := by
  intro h4
  -- Move 1: `domRan x y (acd i0)` adds `domD` to `(x, x)` and `m i0` to `(y, y)`.
  have hdomRan_step := (canSurviveConservative_succ 3 N).mp h4
  obtain ⟨_, h3⟩ := hdomRan_step.2 (.domRan x y ⟨Sn.acd i0⟩ hacd)
  let N1 := applyChoice (.domRan x y ⟨Sn.acd i0⟩ hacd) ()
  have h1_domD : ⟨Sn.domD⟩ ∈ N1.top x x := by
    change ⟨Sn.domD⟩ ∈ ((N.addTopSame x x (drDom ⟨Sn.acd i0⟩)).addTopSame y y
      (drRan ⟨Sn.acd i0⟩)).top x x
    exact Network.mem_addTopSame_top.mpr
      (.inr (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩)))
  have h1_m : drDom (⟨Sn.cd i0⟩ : SnLiteral n) ∈ N1.top y y := by
    change ⟨Sn.m i0⟩ ∈ ((N.addTopSame x x (drDom ⟨Sn.acd i0⟩)).addTopSame y y
      (drRan ⟨Sn.acd i0⟩)).top y y
    exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩)
  have h1_acd : ⟨Sn.acd i0⟩ ∈ N1.top x y := by
    change ⟨Sn.acd i0⟩ ∈ ((N.addTopSame x x (drDom ⟨Sn.acd i0⟩)).addTopSame y y
      (drRan ⟨Sn.acd i0⟩)).top x y
    exact Network.mem_addTopSame_top.mpr (.inr (Network.mem_addTopSame_top.mpr (.inr hacd)))
  have h1_zero : ⟨Sn.zero⟩ ∈ N1.bot x y := hzero
  -- Move 2: `dom y (cd i0)` adds `cd i0` to `(y, w)` for some existing or fresh node `w`.
  have hdom_step := (canSurviveConservative_succ 2 N1).mp h3
  obtain ⟨c2, h2⟩ := hdom_step.2 (.dom y ⟨Sn.cd i0⟩ h1_m)
  -- Uniform helper finishing the remaining 2 moves from any network having
  -- `domD ∈ top x2 x2`, `acd i0 ∈ top x2 y2`, `cd i0 ∈ top y2 w`, `zero ∈ bot x2 y2`.
  have hfinish : ∀ {M : Network (SnLiteral n)} (x2 y2 w : Fin M.size),
      ⟨Sn.domD⟩ ∈ M.top x2 x2 → ⟨Sn.acd i0⟩ ∈ M.top x2 y2 →
      ⟨Sn.cd i0⟩ ∈ M.top y2 w → ⟨Sn.zero⟩ ∈ M.bot x2 y2 →
      ¬ CanSurviveConservative 2 M := by
    intro M x2 y2 w hM_d hM_acd hM_cd hM_zero hM2
    have hcomp1 := (canSurviveConservative_succ 1 M).mp hM2
    obtain ⟨c3, h1⟩ := hcomp1.2 (.comp x2 y2 w ⟨Sn.acd i0⟩ ⟨Sn.cd i0⟩ hM_acd hM_cd)
    cases c3 with
    | none =>
      -- Choice 1: `acd i0 * cd i0 = 0` added to `(x2, w)`.
      let M3 := M.addTopSame x2 w (drComp ⟨Sn.acd i0⟩ ⟨Sn.cd i0⟩)
      have hM3_1 : CanSurviveConservative 1 M3 := h1
      have hM3_cons : M3.Consistent := hM3_1.consistent
      have hM3_zero_xw : ⟨Sn.zero⟩ ∈ M3.top x2 w := by
        have hcomp0 : drComp (⟨Sn.acd i0⟩ : SnLiteral n) ⟨Sn.cd i0⟩ = ⟨Sn.zero⟩ := rfl
        exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, hcomp0.symm⟩)
      have hxw : x2 = w :=
        hM3_cons.eq_of_dom_or_ran (t := ⟨Sn.zero⟩) hM3_zero_xw
          (.inl (by simp [drDom_drStructureOf, snDom]))
      have hM3_zero_xx : ⟨Sn.zero⟩ ∈ M3.top x2 x2 := hxw ▸ hM3_zero_xw
      have hM3_acd : ⟨Sn.acd i0⟩ ∈ M3.top x2 y2 := Network.mem_addTopSame_top.mpr (.inr hM_acd)
      have hM3_d : ⟨Sn.domD⟩ ∈ M3.top x2 x2 := Network.mem_addTopSame_top.mpr (.inr hM_d)
      -- Move 4: `comp x2 x2 y2 0 (acd i0)` (`0 * acd i0 = 0`, `D(acd i0) = domD`).
      have hcomp2 := (canSurviveConservative_succ 0 M3).mp hM3_1
      let mv4 : AbelardMove M3 := .comp x2 x2 y2 ⟨Sn.zero⟩ ⟨Sn.acd i0⟩ hM3_zero_xx hM3_acd
      obtain ⟨c4, h0⟩ := hcomp2.2 mv4
      have hM4_cons : (applyChoice mv4 c4).Consistent := (canSurviveConservative_zero _).mp h0
      cases c4 with
      | none =>
        have hcomp0 : drComp (⟨Sn.zero⟩ : SnLiteral n) ⟨Sn.acd i0⟩ = ⟨Sn.zero⟩ := by
          simp [drComp_drStructureOf, snLiteralComp, snComp]
        have htop : ⟨Sn.zero⟩ ∈ (M3.addTopSame x2 y2 (drComp ⟨Sn.zero⟩ ⟨Sn.acd i0⟩)).top x2 y2 :=
          Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, hcomp0.symm⟩)
        exact hM4_cons.disjoint htop hM_zero
      | some v =>
        cases v with
        | some j =>
          have hz_top : ⟨Sn.zero⟩ ∈ ((M3.addTopSame x2 j ⟨Sn.zero⟩).addBotSame j j
              (drDom ⟨Sn.acd i0⟩)).top x2 j := by
            change ⟨Sn.zero⟩ ∈ (M3.addTopSame x2 j ⟨Sn.zero⟩).top x2 j
            exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩)
          have hxj : x2 = j :=
            hM4_cons.eq_of_dom_or_ran (t := ⟨Sn.zero⟩) hz_top
              (.inl (by simp [drDom_drStructureOf, snDom]))
          have hd_top : ⟨Sn.domD⟩ ∈ ((M3.addTopSame x2 j ⟨Sn.zero⟩).addBotSame j j
              (drDom ⟨Sn.acd i0⟩)).top j j := by
            change ⟨Sn.domD⟩ ∈ (M3.addTopSame x2 j ⟨Sn.zero⟩).top j j
            exact Network.mem_addTopSame_top.mpr (.inr (hxj ▸ hM3_d))
          have hdom_acd : drDom (⟨Sn.acd i0⟩ : SnLiteral n) = ⟨Sn.domD⟩ := rfl
          have hd_bot : ⟨Sn.domD⟩ ∈ ((M3.addTopSame x2 j ⟨Sn.zero⟩).addBotSame j j
              (drDom ⟨Sn.acd i0⟩)).bot j j :=
            Network.mem_addBotSame_bot.mpr (.inl ⟨rfl, rfl, hdom_acd.symm⟩)
          exact hM4_cons.disjoint hd_top hd_bot
        | none =>
          have hz_top : ⟨Sn.zero⟩ ∈ ((M3.addNode.addTopSame x2.castSucc (Fin.last M3.size)
              ⟨Sn.zero⟩).addBotSame (Fin.last M3.size) (Fin.last M3.size)
              (drDom ⟨Sn.acd i0⟩)).top x2.castSucc (Fin.last M3.size) := by
            change ⟨Sn.zero⟩ ∈ (M3.addNode.addTopSame x2.castSucc (Fin.last M3.size)
              ⟨Sn.zero⟩).top x2.castSucc (Fin.last M3.size)
            exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩)
          have hne : x2.castSucc ≠ Fin.last M3.size := Fin.castSucc_ne_last x2
          exact hne (hM4_cons.eq_of_dom_or_ran (t := ⟨Sn.zero⟩) hz_top
            (.inl (by simp [drDom_drStructureOf, snDom])))
    | some v =>
      -- Choice 2: `acd i0 ∈ top x2 v`, `m i0 ∈ bot v v`; Move 4 (`domRan x2 v (acd i0)`) refutes.
      cases v with
      | some j =>
        let M3 := (M.addTopSame x2 j ⟨Sn.acd i0⟩).addBotSame j j (drDom ⟨Sn.cd i0⟩)
        have hM3_1 : CanSurviveConservative 1 M3 := h1
        have hM3_acd : ⟨Sn.acd i0⟩ ∈ M3.top x2 j := by
          change ⟨Sn.acd i0⟩ ∈ (M.addTopSame x2 j ⟨Sn.acd i0⟩).top x2 j
          exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩)
        have hdom_cd : drDom (⟨Sn.cd i0⟩ : SnLiteral n) = ⟨Sn.m i0⟩ := rfl
        have hM3_bot : ⟨Sn.m i0⟩ ∈ M3.bot j j :=
          Network.mem_addBotSame_bot.mpr (.inl ⟨rfl, rfl, hdom_cd.symm⟩)
        have hdr := (canSurviveConservative_succ 0 M3).mp hM3_1
        obtain ⟨_, h0⟩ := hdr.2 (.domRan x2 j ⟨Sn.acd i0⟩ hM3_acd)
        have hcons := (canSurviveConservative_zero _).mp h0
        have hran_acd : drRan (⟨Sn.acd i0⟩ : SnLiteral n) = ⟨Sn.m i0⟩ := rfl
        have hm_top : ⟨Sn.m i0⟩ ∈ ((M3.addTopSame x2 x2 (drDom ⟨Sn.acd i0⟩)).addTopSame j j
            (drRan ⟨Sn.acd i0⟩)).top j j :=
          Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, hran_acd.symm⟩)
        exact hcons.disjoint hm_top hM3_bot
      | none =>
        let M3 := (M.addNode.addTopSame x2.castSucc (Fin.last M.size) ⟨Sn.acd i0⟩).addBotSame
          (Fin.last M.size) (Fin.last M.size) (drDom ⟨Sn.cd i0⟩)
        have hM3_1 : CanSurviveConservative 1 M3 := h1
        have hM3_acd : ⟨Sn.acd i0⟩ ∈ M3.top x2.castSucc (Fin.last M.size) := by
          change ⟨Sn.acd i0⟩ ∈ (M.addNode.addTopSame x2.castSucc (Fin.last M.size)
            ⟨Sn.acd i0⟩).top x2.castSucc (Fin.last M.size)
          exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩)
        have hdom_cd : drDom (⟨Sn.cd i0⟩ : SnLiteral n) = ⟨Sn.m i0⟩ := rfl
        have hM3_bot : ⟨Sn.m i0⟩ ∈ M3.bot (Fin.last M.size) (Fin.last M.size) :=
          Network.mem_addBotSame_bot.mpr (.inl ⟨rfl, rfl, hdom_cd.symm⟩)
        have hdr := (canSurviveConservative_succ 0 M3).mp hM3_1
        obtain ⟨_, h0⟩ := hdr.2 (.domRan x2.castSucc (Fin.last M.size) ⟨Sn.acd i0⟩ hM3_acd)
        have hcons := (canSurviveConservative_zero _).mp h0
        have hran_acd : drRan (⟨Sn.acd i0⟩ : SnLiteral n) = ⟨Sn.m i0⟩ := rfl
        have hm_top : ⟨Sn.m i0⟩ ∈ ((M3.addTopSame x2.castSucc x2.castSucc
            (drDom ⟨Sn.acd i0⟩)).addTopSame (Fin.last M.size) (Fin.last M.size)
            (drRan ⟨Sn.acd i0⟩)).top (Fin.last M.size) (Fin.last M.size) :=
          Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, hran_acd.symm⟩)
        exact hcons.disjoint hm_top hM3_bot
  cases c2 with
  | some j =>
    let M2 := N1.addTopSame y j ⟨Sn.cd i0⟩
    have hM2 : CanSurviveConservative 2 M2 := h2
    refine hfinish (M := M2) x y j ?_ ?_ ?_ ?_ hM2
    · exact Network.mem_addTopSame_top.mpr (.inr h1_domD)
    · exact Network.mem_addTopSame_top.mpr (.inr h1_acd)
    · exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩)
    · exact h1_zero
  | none =>
    let M2 := N1.addNode.addTopSame y.castSucc (Fin.last N1.size) ⟨Sn.cd i0⟩
    have hM2 : CanSurviveConservative 2 M2 := h2
    refine hfinish (M := M2) x.castSucc y.castSucc (Fin.last N1.size) ?_ ?_ ?_ ?_ hM2
    · exact Network.mem_addTopSame_top.mpr
        (.inr ((Network.addNode_top_castSucc N1 x x).symm ▸ h1_domD))
    · exact Network.mem_addTopSame_top.mpr
        (.inr ((Network.addNode_top_castSucc N1 x y).symm ▸ h1_acd))
    · exact Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩)
    · exact (Network.addNode_bot_castSucc N1 x y).symm ▸ h1_zero

/-- Case-1 counterexample for the literal composition table of `main.tex:324-337`: omitting
`d_i * cdb_i`, `cd_i * cdb_i`, and `acd_i * cd_i` gives Abelard a 4-move winning strategy in
`Γ_4(S_n^lit)` for every `n`. -/
theorem not_hasWinningStrategy_snLiteral (n : ℕ) : ¬ HasWinningStrategyFin (SnLiteral n) 4 := by
  rw [hasWinningStrategyFin_iff_conservative, hasWinningStrategyFinConservative_iff]
  intro hwin
  let i0 : Fin (2 * n + 1) := ⟨0, Nat.succ_pos _⟩
  have hne : (⟨Sn.acd i0⟩ : SnLiteral n) ≠ ⟨Sn.zero⟩ := by
    intro h
    have := congrArg SnLiteral.val h
    simp at this
  obtain ⟨c, hc⟩ := hwin ⟨Sn.acd i0⟩ ⟨Sn.zero⟩ hne
  cases c with
  | refAB =>
    rw [initNetwork_refAB] at hc
    let v0 : Fin (netRef (⟨Sn.acd i0⟩ : SnLiteral n) ⟨Sn.zero⟩).size := (0 : Fin 1)
    exact not_survive_four_of_acd_zero v0 v0 i0
      (by rw [netRef_top]; rfl) (by rw [netRef_bot]; rfl) hc
  | nrefAB =>
    rw [initNetwork_nrefAB] at hc
    exact not_survive_four_of_acd_zero (0 : Fin 2) (1 : Fin 2) i0
      (by rw [netNRef_top_zero_one]; rfl) (by rw [netNRef_bot_zero_one]; rfl) hc
  | nrefBA =>
    rw [initNetwork_nrefBA] at hc
    have hcons : (netNRef (⟨Sn.zero⟩ : SnLiteral n) ⟨Sn.acd i0⟩).Consistent := hc.consistent
    let u0 : Fin (netNRef (⟨Sn.zero⟩ : SnLiteral n) ⟨Sn.acd i0⟩).size := (0 : Fin 2)
    let u1 : Fin (netNRef (⟨Sn.zero⟩ : SnLiteral n) ⟨Sn.acd i0⟩).size := (1 : Fin 2)
    have htop0 : (⟨Sn.zero⟩ : SnLiteral n) ∈
        (netNRef (⟨Sn.zero⟩ : SnLiteral n) ⟨Sn.acd i0⟩).top u0 u1 := by
      rw [netNRef_top]; simp [u0, u1]
    have h01 : u0 = u1 :=
      hcons.eq_of_dom_or_ran (t := ⟨Sn.zero⟩) htop0
        (.inl (by simp [drDom_drStructureOf, snDom]))
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  | refBA =>
    -- From `0 ∈ top 0 0, acd i0 ∈ bot 0 0`, Abelard plays `witness 0 0 ranR (acd i0)`.
    rw [initNetwork_refBA] at hc
    have h1 := hc.mono (show 1 ≤ 4 by omega)
    have hstep := (canSurviveConservative_succ 0 _).mp h1
    let N0 := netRef (⟨Sn.zero⟩ : SnLiteral n) ⟨Sn.acd i0⟩
    let v0 : Fin N0.size := (0 : Fin 1)
    have hwit : drComp (⟨Sn.ranR⟩ : SnLiteral n) ⟨Sn.acd i0⟩ ∈ N0.top v0 v0 := by
      have hprod : drComp (⟨Sn.ranR⟩ : SnLiteral n) ⟨Sn.acd i0⟩ = ⟨Sn.zero⟩ := by
        simp [drComp_drStructureOf, snLiteralComp, snComp, snIsDR, snDom]
      rw [hprod]
      exact (netRef_top _ _ v0 v0).symm ▸ rfl
    obtain ⟨cw, h0⟩ := hstep.2 (.witness v0 v0 ⟨Sn.ranR⟩ ⟨Sn.acd i0⟩ hwit)
    have hcons := (canSurviveConservative_zero _).mp h0
    cases cw with
    | some j =>
      have hj : j = v0 := Fin.ext (Nat.lt_one_iff.mp j.2)
      subst hj
      have htop : ⟨Sn.acd i0⟩ ∈ ((N0.addTopSame v0 v0 ⟨Sn.ranR⟩).addTopSame v0 v0
          ⟨Sn.acd i0⟩).top v0 v0 :=
        Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩)
      have hbot : ⟨Sn.acd i0⟩ ∈ ((N0.addTopSame v0 v0 ⟨Sn.ranR⟩).addTopSame v0 v0
          ⟨Sn.acd i0⟩).bot v0 v0 := by
        change ⟨Sn.acd i0⟩ ∈ N0.bot v0 v0
        exact (netRef_bot _ _ v0 v0).symm ▸ rfl
      exact hcons.disjoint htop hbot
    | none =>
      let M1 := (N0.addNode.addTopSame v0.castSucc (Fin.last N0.size)
        ⟨Sn.ranR⟩).addTopSame (Fin.last N0.size) v0.castSucc ⟨Sn.acd i0⟩
      have hran_top : ⟨Sn.ranR⟩ ∈ M1.top v0.castSucc (Fin.last N0.size) :=
        Network.mem_addTopSame_top.mpr
          (.inr (Network.mem_addTopSame_top.mpr (.inl ⟨rfl, rfl, rfl⟩)))
      have heq : v0.castSucc = Fin.last N0.size :=
        hcons.eq_of_dom_or_ran (t := ⟨Sn.ranR⟩) hran_top
          (.inl (by simp [drDom_drStructureOf, snDom]))
      exact Fin.castSucc_ne_last v0 heq

/-- Corollary: for every `n ≥ 4`, Lemma `lem:ws` fails on the literal table `SnLiteral n`. -/
theorem not_hasWinningStrategy_snLiteral_self {n : ℕ} (hn : 4 ≤ n) :
    ¬ HasWinningStrategyFin (SnLiteral n) n := by
  intro hwin
  rw [hasWinningStrategyFin_iff_conservative, hasWinningStrategyFinConservative_iff] at hwin
  apply not_hasWinningStrategy_snLiteral n
  rw [hasWinningStrategyFin_iff_conservative, hasWinningStrategyFinConservative_iff]
  intro a b hab
  obtain ⟨c, hc⟩ := hwin a b hab
  exact ⟨c, hc.mono hn⟩

end Papers.arxiv_2106_02709
