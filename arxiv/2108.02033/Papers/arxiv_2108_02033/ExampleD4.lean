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
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linter.Style
public import Papers.arxiv_2108_02033.ReversibleGkCodes

/-!
# Section 4 Explicit $D_4 \times D_4$ Construction and Verification

This module formalizes Example 4.1 in Section 4 of Korban,
Sahinkaya, and Ustun (`arXiv:2108.02033v1`), together with intended-domain non-vacuity checks
for Theorems 3.2 and 3.3 and formal counterexamples
documenting the statement clarifications recorded in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2108_02033.exampleD4Elements`,
  `Papers.arxiv_2108_02033.exampleD4GeneratorMatrix`: the four elements
  $v_1, v_2, v_3, v_4 \in \mathbb{F}_4[D_2]$ and resulting $8 \times 8$ generator matrix
  $\mathcal{G} = \tau_2^*(v)$ over $G = D_4$.
* `Papers.arxiv_2108_02033.exampleD4GeneratorMatrix_eq`: verification that $\mathcal{G}$
  matches the explicit matrix displayed in Eq. (4.1).
* `Papers.arxiv_2108_02033.exampleD4LinearCode`,
  `Papers.arxiv_2108_02033.exampleD4LinearCode_finrank`,
  `Papers.arxiv_2108_02033.exampleD4LinearCode_natCard`: proof that
  $B_2^*(v) = \langle \mathcal{G} \rangle \subseteq \mathbb{F}_4^8$ has
  $\mathbb{F}_4$-dimension $4$ and cardinality $256$.
* `Papers.arxiv_2108_02033.exampleD4DnaCode`,
  `Papers.arxiv_2108_02033.exampleD4DnaCode_hamming`,
  `Papers.arxiv_2108_02033.exampleD4DnaCode_revComp_ne`: verification of size $256$,
  minimum Hamming distance $4$, and the reverse-complement distance bound
  $d(\mathbf{x}^{rc}, \mathbf{y}) \ge 4$ for all $\mathbf{y} \neq \mathbf{x}^{rc}$.
* `Papers.arxiv_2108_02033.exampleD4_gcWeightEnumerator`,
  `Papers.arxiv_2108_02033.exampleD4GcDnaCode_properties`: verification of
  $GCW(a, b) = 16 a^8 + 224 a^4 b^4 + 16 b^8$ and the $224$-word constant-GC subcode with
  $w = 4$ and $d = 4$.
* `Papers.arxiv_2108_02033.errata_exampleD4_revComp_self_pair`,
  `Papers.arxiv_2108_02033.errata_quasiGroup_not_full_product_invariant`,
  `Papers.arxiv_2108_02033.errata_principal_orthogonal_counterexample`: formal
  counterexamples for `README.md#formalization-notes`.

## Source correspondence

* `main.tex`:
  * Example 4.1 (lines 525--656):
    `exampleD4Elements`, `exampleD4GeneratorMatrix_eq`, `exampleD4LinearCode_finrank`,
    `exampleD4DnaCode_hamming`, `exampleD4_gcWeightEnumerator`, `exampleD4GcDnaCode_properties`.

## Formalization Notes

* Line 527: the displayed formula writes $\sigma(v_1)ba + \sigma(v_1)b$ instead of
  $\sigma(v_3)ba + \sigma(v_4)b$, whereas line 529 defines $\sigma(v_1), \sigma(v_2),
  \sigma(v_3), \sigma(v_4)$ and Eq. (4.1) uses $v_1, v_2, v_3, v_4$.
* Line 548: because $\mathbf{1} = (1, \dots, 1) \in B_2^*(v)$ and $B_2^*(v)$ is reversible,
  $D = \eta(B_2^*(v))$ is closed under reverse-complement ($\mathbf{x} \in D \implies
  \mathbf{x}^{rc} \in D$). Hence $d(\mathbf{x}^{rc}, \mathbf{y}) \ge 4$ holds for all
  $\mathbf{x}, \mathbf{y} \in D$ with $\mathbf{y} \neq \mathbf{x}^{rc}$, while failing at
  $\mathbf{y} = \mathbf{x}^{rc}$ (for example, `AAAAAAAA` and `TTTTTTTT`, as well as the
  self-reverse-complement codeword `ACGTACGT`, in Tables 10 and 11).
-/

public section

namespace Papers.arxiv_2108_02033

open Finset Matrix MonoidAlgebra MvPolynomial TauCeti

/-! ### Explicit $D_4 \times D_4$ Example -/

/-- The four group ring elements $v_1, v_2, v_3, v_4 \in \mathbb{F}_4[D_2]$ from Example 4.1
(line 529), with $\sigma(v_1) = \mathrm{circ}(0, \omega^2)$,
$\sigma(v_2) = \mathrm{circ}(\omega, \omega^2)$, $\sigma(v_3) = \mathrm{circ}(\omega, 1)$, and
$\sigma(v_4) = \mathrm{circ}(0, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def exampleD4Elements : Fin 4 → MonoidAlgebra F4 (DihedralGroup 1)
  | 0 => MonoidAlgebra.single (DihedralGroup.sr 0) (f4Omega ^ 2)
  | 1 => MonoidAlgebra.single (DihedralGroup.r 0) f4Omega +
         MonoidAlgebra.single (DihedralGroup.sr 0) (f4Omega ^ 2)
  | 2 => MonoidAlgebra.single (DihedralGroup.r 0) f4Omega +
         MonoidAlgebra.single (DihedralGroup.sr 0) 1
  | 3 => MonoidAlgebra.single (DihedralGroup.sr 0) 1

/-- The $8 \times 8$ generator matrix $\mathcal{G} = \tau_2^*(v)$ of Example 4.1 over $G = D_4$
and $T_i = D_2$. -/
@[nolint defsWithUnderscore]
noncomputable def exampleD4GeneratorMatrix : Matrix (Fin 8) (Fin 8) F4 :=
  (dihedralGeneratorMatrix 2 1 exampleD4Elements).submatrix
    (finCongr (by decide : 8 = (2 * 2) * (2 * 1)))
    (finCongr (by decide : 8 = (2 * 2) * (2 * 1)))

theorem exampleD4GeneratorMatrix_def :
    exampleD4GeneratorMatrix =
      (dihedralGeneratorMatrix 2 1 exampleD4Elements).submatrix
        (finCongr (by decide : 8 = (2 * 2) * (2 * 1)))
        (finCongr (by decide : 8 = (2 * 2) * (2 * 1))) := by
  unfold exampleD4GeneratorMatrix
  rfl

/-- The explicit $8 \times 8$ matrix displayed in Eq. (4.1) (lines 535--544). -/
@[nolint defsWithUnderscore]
noncomputable def explicitExampleMatrix : Matrix (Fin 8) (Fin 8) F4 :=
  Matrix.of ![
    ![0, f4Omega ^ 2, f4Omega, f4Omega ^ 2, f4Omega, 1, 0, 1],
    ![f4Omega ^ 2, 0, f4Omega ^ 2, f4Omega, 1, f4Omega, 1, 0],
    ![f4Omega, f4Omega ^ 2, 0, f4Omega ^ 2, 0, 1, f4Omega, 1],
    ![f4Omega ^ 2, f4Omega, f4Omega ^ 2, 0, 1, 0, 1, f4Omega],
    ![f4Omega, 1, 0, 1, 0, f4Omega ^ 2, f4Omega, f4Omega ^ 2],
    ![1, f4Omega, 1, 0, f4Omega ^ 2, 0, f4Omega ^ 2, f4Omega],
    ![0, 1, f4Omega, 1, f4Omega, f4Omega ^ 2, 0, f4Omega ^ 2],
    ![1, 0, 1, f4Omega, f4Omega ^ 2, f4Omega, f4Omega ^ 2, 0]
  ]

private theorem dihedral2_toEquiv_0 :
    (dihedralFixedOrdering 2).toEquiv 0 = DihedralGroup.r 0 :=
  dihedralFixedOrdering_toEquiv_lt 2 0 (by decide)

private theorem dihedral2_toEquiv_1 :
    (dihedralFixedOrdering 2).toEquiv 1 = DihedralGroup.r 1 :=
  dihedralFixedOrdering_toEquiv_lt 2 1 (by decide)

private theorem dihedral2_toEquiv_2 :
    (dihedralFixedOrdering 2).toEquiv 2 = DihedralGroup.sr 1 :=
  dihedralFixedOrdering_toEquiv_ge 2 2 (by decide)

private theorem dihedral2_toEquiv_3 :
    (dihedralFixedOrdering 2).toEquiv 3 = DihedralGroup.sr 0 :=
  dihedralFixedOrdering_toEquiv_ge 2 3 (by decide)

private theorem dihedral2_symm_r0 :
    (dihedralFixedOrdering 2).toEquiv.symm (DihedralGroup.r 0) = 0 :=
  (dihedralFixedOrdering 2).toEquiv.symm_apply_eq.mpr dihedral2_toEquiv_0.symm

private theorem dihedral2_symm_r1 :
    (dihedralFixedOrdering 2).toEquiv.symm (DihedralGroup.r 1) = 1 :=
  (dihedralFixedOrdering 2).toEquiv.symm_apply_eq.mpr dihedral2_toEquiv_1.symm

private theorem dihedral2_symm_sr1 :
    (dihedralFixedOrdering 2).toEquiv.symm (DihedralGroup.sr 1) = 2 :=
  (dihedralFixedOrdering 2).toEquiv.symm_apply_eq.mpr dihedral2_toEquiv_2.symm

private theorem dihedral2_symm_sr0 :
    (dihedralFixedOrdering 2).toEquiv.symm (DihedralGroup.sr 0) = 3 :=
  (dihedralFixedOrdering 2).toEquiv.symm_apply_eq.mpr dihedral2_toEquiv_3.symm

private theorem dihedral1_toEquiv_0 :
    (dihedralFixedOrdering 1).toEquiv 0 = DihedralGroup.r 0 :=
  dihedralFixedOrdering_toEquiv_lt 1 0 (by decide)

private theorem dihedral1_toEquiv_1 :
    (dihedralFixedOrdering 1).toEquiv 1 = DihedralGroup.sr 0 :=
  dihedralFixedOrdering_toEquiv_ge 1 1 (by decide)

private def dihedral2Elem : Fin 4 → DihedralGroup 2
  | 0 => .r 0
  | 1 => .r 1
  | 2 => .sr 1
  | 3 => .sr 0

private theorem dihedral2_toEquiv_eq (i : Fin 4) :
    (dihedralFixedOrdering 2).toEquiv i = dihedral2Elem i := by
  fin_cases i
  · exact dihedral2_toEquiv_0
  · exact dihedral2_toEquiv_1
  · exact dihedral2_toEquiv_2
  · exact dihedral2_toEquiv_3

private theorem dihedral2_symm_eq (g : DihedralGroup 2) :
    (dihedralFixedOrdering 2).toEquiv.symm g =
      match g with
      | .r 0 => 0
      | .r 1 => 1
      | .sr 1 => 2
      | .sr 0 => 3 := by
  rcases g with i | i <;> fin_cases i
  · exact dihedral2_symm_r0
  · exact dihedral2_symm_r1
  · exact dihedral2_symm_sr0
  · exact dihedral2_symm_sr1

private theorem dihedral1_toEquiv_eq (i : Fin 2) :
    (dihedralFixedOrdering 1).toEquiv i = if i = 0 then .r 0 else .sr 0 := by
  fin_cases i
  · exact dihedral1_toEquiv_0
  · exact dihedral1_toEquiv_1

/-! ### Computable $\mathbb{F}_4$-Arithmetic Model via `DnaBase` -/

/-- Addition on `DnaBase` corresponding to addition in $\mathbb{F}_4$ via $\eta$. -/
@[nolint defsWithUnderscore]
def baseAdd : DnaBase → DnaBase → DnaBase
  | .A, y => y
  | x, .A => x
  | .T, .T => .A
  | .T, .C => .G
  | .T, .G => .C
  | .C, .T => .G
  | .C, .C => .A
  | .C, .G => .T
  | .G, .T => .C
  | .G, .C => .T
  | .G, .G => .A

/-- Multiplication on `DnaBase` corresponding to multiplication in $\mathbb{F}_4$ via $\eta$. -/
@[nolint defsWithUnderscore]
def baseMul : DnaBase → DnaBase → DnaBase
  | .A, _ => .A
  | _, .A => .A
  | .T, y => y
  | x, .T => x
  | .C, .C => .G
  | .C, .G => .T
  | .G, .C => .T
  | .G, .G => .C

private theorem baseAdd_assoc (x y z : DnaBase) :
    baseAdd (baseAdd x y) z = baseAdd x (baseAdd y z) := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem baseAdd_comm (x y : DnaBase) :
    baseAdd x y = baseAdd y x := by
  cases x <;> cases y <;> rfl

private theorem baseAdd_self (x : DnaBase) :
    baseAdd x x = .A := by
  cases x <;> rfl

private theorem baseAdd_baseMul (r x y : DnaBase) :
    baseAdd (baseMul r x) (baseMul r y) = baseMul r (baseAdd x y) := by
  cases r <;> cases x <;> cases y <;> rfl

private theorem baseAdd_baseMul_right (x y r : DnaBase) :
    baseAdd (baseMul x r) (baseMul y r) = baseMul (baseAdd x y) r := by
  cases x <;> cases y <;> cases r <;> rfl

private theorem f4_add_self (x : F4) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

private theorem f4_omega_add_omega_sq : f4Omega + f4Omega ^ 2 = 1 := by
  calc f4Omega + f4Omega ^ 2 = f4Omega + (f4Omega + 1) := by rw [f4Omega_add_one]
    _ = (f4Omega + f4Omega) + 1 := (add_assoc _ _ _).symm
    _ = 1 := by rw [f4_add_self, zero_add]

private theorem f4_omega_cube : f4Omega ^ 3 = 1 := by
  calc f4Omega ^ 3 = f4Omega * f4Omega ^ 2 := by ring
    _ = f4Omega * (f4Omega + 1) := by rw [f4Omega_add_one]
    _ = (f4Omega ^ 2 + f4Omega) + 0 := by ring
    _ = (f4Omega ^ 2 + f4Omega) + (1 + 1) := by rw [f4_add_self (1 : F4)]
    _ = (f4Omega ^ 2 + f4Omega + 1) + 1 := by abel
    _ = 0 + 1 := by rw [f4Omega_sq_add_f4Omega_add_one]
    _ = 1 := zero_add 1

private theorem f4_omega_pow_four : f4Omega ^ 4 = f4Omega := by
  calc f4Omega ^ 4 = f4Omega ^ 3 * f4Omega := by ring
    _ = 1 * f4Omega := by rw [f4_omega_cube]
    _ = f4Omega := one_mul _

theorem eta_add (x y : F4) : eta (x + y) = baseAdd (eta x) (eta y) := by
  obtain ⟨a, rfl⟩ := eta.symm.surjective x
  obtain ⟨b, rfl⟩ := eta.symm.surjective y
  cases a <;> cases b <;>
    simp [baseAdd, f4_add_self, f4_omega_add_omega_sq, add_comm]

theorem eta_mul (x y : F4) : eta (x * y) = baseMul (eta x) (eta y) := by
  have h12 : f4Omega * f4Omega ^ 2 = 1 := by
    calc f4Omega * f4Omega ^ 2 = f4Omega ^ 3 := by ring
      _ = 1 := f4_omega_cube
  have h21 : f4Omega ^ 2 * f4Omega = 1 := by
    calc f4Omega ^ 2 * f4Omega = f4Omega ^ 3 := by ring
      _ = 1 := f4_omega_cube
  have h22 : f4Omega ^ 2 * f4Omega ^ 2 = f4Omega := by
    calc f4Omega ^ 2 * f4Omega ^ 2 = f4Omega ^ 4 := by ring
      _ = f4Omega := f4_omega_pow_four
  obtain ⟨a, rfl⟩ := eta.symm.surjective x
  obtain ⟨b, rfl⟩ := eta.symm.surjective y
  cases a <;> cases b <;>
    simp [baseMul, h12, h21, h22, ← sq]

private theorem coeff_exampleD4Elements_eta (k : Fin 4) (g : DihedralGroup 1) :
    eta ((exampleD4Elements k).coeff g) =
      match k, g with
      | 0, .sr _ => .G
      | 1, .r _ => .C
      | 1, .sr _ => .G
      | 2, .r _ => .C
      | 2, .sr _ => .T
      | 3, .sr _ => .T
      | _, _ => .A := by
  fin_cases k <;> rcases g with i | i <;>
    (obtain rfl : i = 0 := Subsingleton.elim i 0
     simp [-DihedralGroup.r_zero, exampleD4Elements,
       eta_zero, eta_one, eta_f4Omega, eta_f4Omega_sq])

/-- Explicit $8 \times 8$ generator matrix over `DnaBase` corresponding entrywise via $\eta$ to
`explicitExampleMatrix`. -/
@[nolint defsWithUnderscore]
def baseGenMatrix : Matrix (Fin 8) (Fin 8) DnaBase :=
  Matrix.of ![
    ![.A, .G, .C, .G, .C, .T, .A, .T],
    ![.G, .A, .G, .C, .T, .C, .T, .A],
    ![.C, .G, .A, .G, .A, .T, .C, .T],
    ![.G, .C, .G, .A, .T, .A, .T, .C],
    ![.C, .T, .A, .T, .A, .G, .C, .G],
    ![.T, .C, .T, .A, .G, .A, .G, .C],
    ![.A, .T, .C, .T, .C, .G, .A, .G],
    ![.T, .A, .T, .C, .G, .C, .G, .A]
  ]

theorem eta_explicitExampleMatrix (i j : Fin 8) :
    eta (explicitExampleMatrix i j) = baseGenMatrix i j := by
  fin_cases i <;> fin_cases j <;> simp [explicitExampleMatrix, baseGenMatrix]

/-- Eq. (4.1): $\mathcal{G} = \tau_2^*(v)$ equals the explicit $8 \times 8$
matrix displayed in Example 4.1. -/
theorem exampleD4GeneratorMatrix_eq : exampleD4GeneratorMatrix = explicitExampleMatrix := by
  ext r c
  apply eta.injective
  unfold exampleD4GeneratorMatrix
  rw [Matrix.submatrix_apply, dihedralGeneratorMatrix_def]
  change eta (tauKStar (dihedralFixedOrdering 2).toEquiv
    (fun _ => (dihedralFixedOrdering 1).toEquiv) exampleD4Elements
    (finCongr (by decide : 8 = (2 * 2) * (2 * 1)) r)
    (finCongr (by decide : 8 = (2 * 2) * (2 * 1)) c)) =
    eta (explicitExampleMatrix r c)
  obtain ⟨⟨i₁, i₂⟩, hi⟩ :=
    finProdFinEquiv.surjective (finCongr (by decide : 8 = (2 * 2) * (2 * 1)) r)
  obtain ⟨⟨j₁, j₂⟩, hj⟩ :=
    finProdFinEquiv.surjective (finCongr (by decide : 8 = (2 * 2) * (2 * 1)) c)
  rw [← hi, ← hj, tauKStar_apply]
  have hr : r =
      (finCongr (by decide : 8 = (2 * 2) * (2 * 1))).symm (finProdFinEquiv (i₁, i₂)) := by
    rw [hi, Equiv.symm_apply_apply]
  have hc : c =
      (finCongr (by decide : 8 = (2 * 2) * (2 * 1))).symm (finProdFinEquiv (j₁, j₂)) := by
    rw [hj, Equiv.symm_apply_apply]
  rw [hr, hc, eta_explicitExampleMatrix]
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    (dsimp only
     simp only [dihedral2_toEquiv_eq, dihedral2_symm_eq, dihedral1_toEquiv_eq, dihedral2Elem,
       coeff_exampleD4Elements_eta, baseGenMatrix, finProdFinEquiv, Equiv.coe_fn_mk]
     decide)

/-- Encoding map `(Fin 4 → DnaBase) → (Fin 8 → DnaBase)` taking linear combinations of the four
independent basis rows `(0, 1, 2, 4)` of `baseGenMatrix`. -/
@[nolint defsWithUnderscore]
def baseEncode4 (u : Fin 4 → DnaBase) : Fin 8 → DnaBase :=
  fun j =>
    baseAdd (baseAdd (baseMul (u 0) (baseGenMatrix 0 j)) (baseMul (u 1) (baseGenMatrix 1 j)))
      (baseAdd (baseMul (u 2) (baseGenMatrix 2 j)) (baseMul (u 3) (baseGenMatrix 4 j)))

/-- Tuple-based encoding map `(DnaBase × DnaBase × DnaBase × DnaBase) → (Fin 8 → DnaBase)`
for fast kernel evaluation. -/
private def tupleEncode4 (t : DnaBase × DnaBase × DnaBase × DnaBase) : Fin 8 → DnaBase :=
  fun j =>
    baseAdd (baseAdd (baseMul t.1 (baseGenMatrix 0 j)) (baseMul t.2.1 (baseGenMatrix 1 j)))
      (baseAdd (baseMul t.2.2.1 (baseGenMatrix 2 j)) (baseMul t.2.2.2 (baseGenMatrix 4 j)))

private def tuple4Equiv : (DnaBase × DnaBase × DnaBase × DnaBase) ≃ (Fin 4 → DnaBase) where
  toFun t := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
  invFun u := (u 0, u 1, u 2, u 3)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv u := by
    ext i
    fin_cases i <;> rfl

private theorem baseEncode4_tuple4Equiv (t : DnaBase × DnaBase × DnaBase × DnaBase) :
    baseEncode4 (tuple4Equiv t) = tupleEncode4 t := rfl

private theorem baseAdd2_interchange (a₁ b₁ a₂ b₂ : DnaBase) :
    baseAdd (baseAdd a₁ b₁) (baseAdd a₂ b₂) = baseAdd (baseAdd a₁ a₂) (baseAdd b₁ b₂) := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

private theorem tupleEncode4_add (s t : DnaBase × DnaBase × DnaBase × DnaBase) (j : Fin 8) :
    baseAdd (tupleEncode4 s j) (tupleEncode4 t j) =
      tupleEncode4 (baseAdd s.1 t.1, baseAdd s.2.1 t.2.1,
        baseAdd s.2.2.1 t.2.2.1, baseAdd s.2.2.2 t.2.2.2) j := by
  dsimp only [tupleEncode4]
  generalize baseGenMatrix 0 j = r0
  generalize baseGenMatrix 1 j = r1
  generalize baseGenMatrix 2 j = r2
  generalize baseGenMatrix 4 j = r4
  rw [baseAdd2_interchange]
  conv_lhs => arg 1; rw [baseAdd2_interchange]
  conv_lhs => arg 2; rw [baseAdd2_interchange]
  rw [baseAdd_baseMul_right, baseAdd_baseMul_right, baseAdd_baseMul_right, baseAdd_baseMul_right]

private def allPairs : List (DnaBase × DnaBase) :=
  let bases : List DnaBase := [.A, .T, .C, .G]
  bases.flatMap fun a => bases.map fun b => (a, b)

private theorem allPairs_nodup : allPairs.Nodup := by
  decide

private theorem allPairs_toFinset : allPairs.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup allPairs_nodup]
  decide

private theorem mem_allPairs (p : DnaBase × DnaBase) : p ∈ allPairs := by
  rw [← List.mem_toFinset, allPairs_toFinset]
  exact Finset.mem_univ p

private theorem tupleEncode4_min_weight (t : DnaBase × DnaBase × DnaBase × DnaBase)
    (ht : t ≠ (.A, .A, .A, .A)) :
    4 ≤ hammingDist (tupleEncode4 t) (tupleEncode4 (.A, .A, .A, .A)) := by
  have hall : ∀ a b : DnaBase, ∀ q ∈ allPairs,
      (a, b, q.1, q.2) ≠ (.A, .A, .A, .A) →
      4 ≤ hammingDist (tupleEncode4 (a, b, q.1, q.2)) (tupleEncode4 (.A, .A, .A, .A)) := by
    intro a b
    cases a <;> cases b <;> decide
  rcases t with ⟨a, b, c, d⟩
  exact hall a b (c, d) (mem_allPairs (c, d)) ht

private theorem tupleEncode4_injective : Function.Injective tupleEncode4 := by
  intro s t h
  let d : DnaBase × DnaBase × DnaBase × DnaBase :=
    (baseAdd s.1 t.1, baseAdd s.2.1 t.2.1, baseAdd s.2.2.1 t.2.2.1, baseAdd s.2.2.2 t.2.2.2)
  have hd_eq : tupleEncode4 d = tupleEncode4 (.A, .A, .A, .A) := by
    ext j
    rw [← tupleEncode4_add, h, baseAdd_self]
    rfl
  have hd0 : d = (.A, .A, .A, .A) := by
    by_contra hne
    have h4 := tupleEncode4_min_weight d hne
    rw [hd_eq, hammingDist_self] at h4
    omega
  rcases s with ⟨s0, s1, s2, s3⟩
  rcases t with ⟨t0, t1, t2, t3⟩
  have h0 : baseAdd s0 t0 = .A := congrArg Prod.fst hd0
  have h1 : baseAdd s1 t1 = .A := congrArg (fun p => p.2.1) hd0
  have h2 : baseAdd s2 t2 = .A := congrArg (fun p => p.2.2.1) hd0
  have h3 : baseAdd s3 t3 = .A := congrArg (fun p => p.2.2.2) hd0
  have hs0 : s0 = t0 := by cases s0 <;> cases t0 <;> simp [baseAdd] at h0 ⊢
  have hs1 : s1 = t1 := by cases s1 <;> cases t1 <;> simp [baseAdd] at h1 ⊢
  have hs2 : s2 = t2 := by cases s2 <;> cases t2 <;> simp [baseAdd] at h2 ⊢
  have hs3 : s3 = t3 := by cases s3 <;> cases t3 <;> simp [baseAdd] at h3 ⊢
  subst hs0; subst hs1; subst hs2; subst hs3; rfl

private theorem baseEncode4_injective : Function.Injective baseEncode4 := by
  intro u w h
  have h' : tupleEncode4 (tuple4Equiv.symm u) = tupleEncode4 (tuple4Equiv.symm w) := by
    simpa only [← baseEncode4_tuple4Equiv, Equiv.apply_symm_apply] using h
  exact tuple4Equiv.symm.injective (tupleEncode4_injective h')

/-- The linear code $B_2^*(v) = \langle \mathcal{G} \rangle \subseteq \mathbb{F}_4^8$ of
Example 4.1. -/
@[nolint defsWithUnderscore]
noncomputable def exampleD4LinearCode : LinearCode F4 (Fin 8) :=
  Submodule.span F4 (Set.range exampleD4GeneratorMatrix.row)

theorem exampleD4LinearCode_def :
    exampleD4LinearCode = Submodule.span F4 (Set.range exampleD4GeneratorMatrix.row) := by
  unfold exampleD4LinearCode
  rfl

/-- The DNA code $D = \eta(B_2^*(v)) \subseteq S_{D_4}^8$ of Example 4.1. -/
@[nolint defsWithUnderscore]
noncomputable def exampleD4DnaCode : Set (Fin 8 → DnaBase) :=
  (etaWord 8) '' (exampleD4LinearCode : Set (Fin 8 → F4))

theorem exampleD4DnaCode_def :
    exampleD4DnaCode = (etaWord 8) '' (exampleD4LinearCode : Set (Fin 8 → F4)) := by
  unfold exampleD4DnaCode
  rfl

/-- Linear map `(Fin 4 → F4) →ₗ[F4] (Fin 8 → F4)` spanning `exampleD4LinearCode`. -/
@[nolint defsWithUnderscore]
noncomputable def f4Encode4 : (Fin 4 → F4) →ₗ[F4] (Fin 8 → F4) where
  toFun u :=
    u 0 • exampleD4GeneratorMatrix.row 0 + u 1 • exampleD4GeneratorMatrix.row 1 +
      u 2 • exampleD4GeneratorMatrix.row 2 + u 3 • exampleD4GeneratorMatrix.row 4
  map_add' u w := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

theorem f4Encode4_apply (u : Fin 4 → F4) :
    f4Encode4 u =
      u 0 • exampleD4GeneratorMatrix.row 0 + u 1 • exampleD4GeneratorMatrix.row 1 +
        u 2 • exampleD4GeneratorMatrix.row 2 + u 3 • exampleD4GeneratorMatrix.row 4 := by
  rfl

private theorem etaWord_f4Encode4 (u : Fin 4 → F4) :
    etaWord 8 (f4Encode4 u) = baseEncode4 (fun i => eta (u i)) := by
  ext j
  simp only [etaWord_apply, f4Encode4, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, Matrix.row_apply, smul_eq_mul, exampleD4GeneratorMatrix_eq, eta_add, eta_mul,
    eta_explicitExampleMatrix, baseEncode4, baseAdd_assoc]

theorem f4Encode4_injective : Function.Injective f4Encode4 := by
  intro u w h
  have hbase : baseEncode4 (fun i => eta (u i)) = baseEncode4 (fun i => eta (w i)) := by
    rw [← etaWord_f4Encode4, ← etaWord_f4Encode4, h]
  have hfun := baseEncode4_injective hbase
  ext i
  exact eta.injective (congrFun hfun i)

theorem range_f4Encode4_eq_exampleD4LinearCode :
    LinearMap.range f4Encode4 = exampleD4LinearCode := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨4, rfl⟩)
  · rw [exampleD4LinearCode, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hrow : ∀ r : Fin 8, ∃ u : Fin 4 → F4, f4Encode4 u = exampleD4GeneratorMatrix.row r := by
      intro r
      have hbase : ∃ t : DnaBase × DnaBase × DnaBase × DnaBase,
          tupleEncode4 t = baseGenMatrix r := by
        fin_cases r <;> decide
      obtain ⟨t, ht⟩ := hbase
      refine ⟨fun k => eta.symm (tuple4Equiv t k), ?_⟩
      apply (etaWord 8).injective
      rw [etaWord_f4Encode4]
      ext j
      simp only [Equiv.apply_symm_apply, baseEncode4_tuple4Equiv, ht, etaWord_apply,
        Matrix.row_apply, exampleD4GeneratorMatrix_eq, eta_explicitExampleMatrix]
    obtain ⟨u, hu⟩ := hrow i
    exact ⟨u, hu⟩

/-- The code $B_2^*(v)$ in Example 4.1 has $\mathbb{F}_4$-dimension $4$. -/
theorem exampleD4LinearCode_finrank : Module.finrank F4 exampleD4LinearCode = 4 := by
  rw [← range_f4Encode4_eq_exampleD4LinearCode,
    ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective f4Encode4 f4Encode4_injective),
    Module.finrank_fin_fun]

/-- The code $B_2^*(v)$ in Example 4.1 has cardinality $256$. -/
theorem exampleD4LinearCode_natCard : Nat.card exampleD4LinearCode = 256 := by
  let _ : Fintype F4 := Fintype.ofFinite F4
  rw [← range_f4Encode4_eq_exampleD4LinearCode,
    ← Nat.card_congr (LinearEquiv.ofInjective f4Encode4 f4Encode4_injective).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  rfl

private theorem exampleD4DnaCode_eq_range_tupleEncode4 :
    exampleD4DnaCode = Set.range tupleEncode4 := by
  ext x
  simp only [exampleD4DnaCode, Set.mem_image, SetLike.mem_coe,
    ← range_f4Encode4_eq_exampleD4LinearCode, LinearMap.mem_range, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨tuple4Equiv.symm (fun i => eta (u i)), ?_⟩
    rw [← baseEncode4_tuple4Equiv, Equiv.apply_symm_apply, etaWord_f4Encode4]
  · rintro ⟨t, rfl⟩
    refine ⟨f4Encode4 (fun i => eta.symm (tuple4Equiv t i)), ⟨_, rfl⟩, ?_⟩
    rw [etaWord_f4Encode4, ← baseEncode4_tuple4Equiv]
    simp

/-- The DNA code $D = \eta(B_2^*(v))$ in Example 4.1 has $256$ codewords. -/
theorem exampleD4DnaCode_ncard : exampleD4DnaCode.ncard = 256 := by
  rw [exampleD4DnaCode_eq_range_tupleEncode4,
    Set.ncard_range_of_injective tupleEncode4_injective,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    DnaBase.card_eq_four]

private theorem hammingDist_baseAdd_cancel (x y z : Fin 8 → DnaBase) :
    hammingDist (fun j => baseAdd (x j) (y j)) (fun j => baseAdd (x j) (z j)) =
      hammingDist y z := by
  simp only [hammingDist, ne_eq]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases x j <;> cases y j <;> cases z j <;> decide

private def revCompTuple (t : DnaBase × DnaBase × DnaBase × DnaBase) :
    DnaBase × DnaBase × DnaBase × DnaBase :=
  (baseAdd (baseAdd (baseAdd t.1 t.2.1) t.2.2.1) .G,
   baseAdd (baseAdd t.1 t.2.2.1) t.2.2.2,
   baseAdd (baseAdd t.1 t.2.1) t.2.2.2,
   baseAdd (baseAdd (baseAdd t.2.1 t.2.2.1) t.2.2.2) .G)

private theorem baseAdd_assoc_comm_four (x₁ y₁ x₂ y₂ : DnaBase) :
    baseAdd (baseAdd x₁ y₁) (baseAdd x₂ y₂) = baseAdd (baseAdd x₁ x₂) (baseAdd y₁ y₂) :=
  baseAdd2_interchange x₁ y₁ x₂ y₂

private theorem complement_baseAdd (x y : DnaBase) :
    (baseAdd x y).complement = baseAdd x.complement y := by
  cases x <;> cases y <;> rfl

private theorem tupleEncode4_revComp_1 (a : DnaBase) :
    dnaRevComp (tupleEncode4 (a, .A, .A, .A)) = tupleEncode4 (revCompTuple (a, .A, .A, .A)) := by
  ext j
  fin_cases j <;> cases a <;> decide

private theorem tupleEncode4_revComp_2 (b : DnaBase) :
    dnaRevComp (tupleEncode4 (.A, b, .A, .A)) = tupleEncode4 (revCompTuple (.A, b, .A, .A)) := by
  ext j
  fin_cases j <;> cases b <;> decide

private theorem tupleEncode4_revComp_3 (c : DnaBase) :
    dnaRevComp (tupleEncode4 (.A, .A, c, .A)) = tupleEncode4 (revCompTuple (.A, .A, c, .A)) := by
  ext j
  fin_cases j <;> cases c <;> decide

private theorem tupleEncode4_revComp_4 (d : DnaBase) :
    dnaRevComp (tupleEncode4 (.A, .A, .A, d)) = tupleEncode4 (revCompTuple (.A, .A, .A, d)) := by
  ext j
  fin_cases j <;> cases d <;> decide

private theorem baseMul_zero_left (r : DnaBase) : baseMul .A r = .A := rfl

private theorem complement_eq_baseAdd_T (b : DnaBase) : b.complement = baseAdd b .T := by
  cases b <;> rfl

private theorem baseAdd_zero_left (x : DnaBase) : baseAdd .A x = x := rfl

private theorem baseAdd_zero_right (x : DnaBase) : baseAdd x .A = x := by
  cases x <;> rfl

private theorem tupleEncode4_split (a b c d : DnaBase) (j : Fin 8) :
    tupleEncode4 (a, b, c, d) j =
      baseAdd
        (baseAdd (tupleEncode4 (a, .A, .A, .A) j) (tupleEncode4 (.A, b, .A, .A) j))
        (baseAdd (tupleEncode4 (.A, .A, c, .A) j) (tupleEncode4 (.A, .A, .A, d) j)) := by
  simp only [tupleEncode4, baseMul_zero_left, baseAdd_zero_left, baseAdd_zero_right]

private theorem revCompTuple_split (a b c d : DnaBase) :
    revCompTuple (a, b, c, d) =
      let r1 := revCompTuple (a, .A, .A, .A)
      let r2 := revCompTuple (.A, b, .A, .A)
      let r3 := revCompTuple (.A, .A, c, .A)
      let r4 := revCompTuple (.A, .A, .A, d)
      (baseAdd (baseAdd (baseAdd r1.1 r2.1) (baseAdd r3.1 r4.1)) .G,
       baseAdd (baseAdd r1.2.1 r2.2.1) (baseAdd r3.2.1 r4.2.1),
       baseAdd (baseAdd r1.2.2.1 r2.2.2.1) (baseAdd r3.2.2.1 r4.2.2.1),
       baseAdd (baseAdd (baseAdd r1.2.2.2 r2.2.2.2) (baseAdd r3.2.2.2 r4.2.2.2)) .G) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem tupleEncode4_revComp (t : DnaBase × DnaBase × DnaBase × DnaBase) :
    dnaRevComp (tupleEncode4 t) = tupleEncode4 (revCompTuple t) := by
  rcases t with ⟨a, b, c, d⟩
  ext j
  have h1 := congrFun (tupleEncode4_revComp_1 a) j
  have h2 := congrFun (tupleEncode4_revComp_2 b) j
  have h3 := congrFun (tupleEncode4_revComp_3 c) j
  have h4 := congrFun (tupleEncode4_revComp_4 d) j
  simp only [dnaRevComp_apply, complement_eq_baseAdd_T] at h1 h2 h3 h4
  have hR : tupleEncode4 (revCompTuple (a, b, c, d)) j =
      baseAdd
        (baseAdd
          (baseAdd (tupleEncode4 (revCompTuple (a, .A, .A, .A)) j)
            (tupleEncode4 (revCompTuple (.A, b, .A, .A)) j))
          (baseAdd (tupleEncode4 (revCompTuple (.A, .A, c, .A)) j)
            (tupleEncode4 (revCompTuple (.A, .A, .A, d)) j)))
        (tupleEncode4 (.G, .A, .A, .G) j) := by
    let r1 := revCompTuple (a, .A, .A, .A)
    let r2 := revCompTuple (.A, b, .A, .A)
    let r3 := revCompTuple (.A, .A, c, .A)
    let r4 := revCompTuple (.A, .A, .A, d)
    have h12 : baseAdd (tupleEncode4 r1 j) (tupleEncode4 r2 j) =
        tupleEncode4 (baseAdd r1.1 r2.1, baseAdd r1.2.1 r2.2.1,
          baseAdd r1.2.2.1 r2.2.2.1, baseAdd r1.2.2.2 r2.2.2.2) j :=
      tupleEncode4_add r1 r2 j
    have h34 : baseAdd (tupleEncode4 r3 j) (tupleEncode4 r4 j) =
        tupleEncode4 (baseAdd r3.1 r4.1, baseAdd r3.2.1 r4.2.1,
          baseAdd r3.2.2.1 r4.2.2.1, baseAdd r3.2.2.2 r4.2.2.2) j :=
      tupleEncode4_add r3 r4 j
    rw [h12, h34, tupleEncode4_add, tupleEncode4_add, revCompTuple_split]
    dsimp only [r1, r2, r3, r4]
    simp only [baseAdd_zero_right]
  have hones : tupleEncode4 (.G, .A, .A, .G) j = .T := by
    fin_cases j <;> rfl
  rw [hR, hones, ← h1, ← h2, ← h3, ← h4]
  simp only [dnaRevComp_apply, complement_eq_baseAdd_T]
  conv_lhs => arg 1; rw [tupleEncode4_split]
  generalize tupleEncode4 (a, .A, .A, .A) (Fin.rev j) = x1
  generalize tupleEncode4 (.A, b, .A, .A) (Fin.rev j) = x2
  generalize tupleEncode4 (.A, .A, c, .A) (Fin.rev j) = x3
  generalize tupleEncode4 (.A, .A, .A, d) (Fin.rev j) = x4
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> rfl

/-- Example 4.1: the $256$-word DNA code $D = \eta(B_2^*(v))$ satisfies the
Hamming distance constraint with $d = 4$. -/
theorem exampleD4DnaCode_hamming : SatisfiesHammingConstraint exampleD4DnaCode 4 := by
  rw [exampleD4DnaCode_eq_range_tupleEncode4]
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
  let d : DnaBase × DnaBase × DnaBase × DnaBase :=
    (baseAdd s.1 t.1, baseAdd s.2.1 t.2.1, baseAdd s.2.2.1 t.2.2.1, baseAdd s.2.2.2 t.2.2.2)
  have hd : d ≠ (.A, .A, .A, .A) := by
    intro h0
    apply hne
    ext j
    have hadd : baseAdd (tupleEncode4 s j) (tupleEncode4 t j) = .A := by
      rw [tupleEncode4_add]
      change tupleEncode4 d j = .A
      rw [h0]
      rfl
    generalize h2 : tupleEncode4 s j = x at hadd ⊢
    generalize h3 : tupleEncode4 t j = y at hadd ⊢
    cases x <;> cases y <;> simp [baseAdd] at hadd ⊢
  have hdist : hammingDist (tupleEncode4 s) (tupleEncode4 t) =
      hammingDist (tupleEncode4 d) (tupleEncode4 (.A, .A, .A, .A)) := by
    rw [hammingDist_comm, ← hammingDist_baseAdd_cancel (tupleEncode4 s)]
    congr 1
    · ext j
      exact tupleEncode4_add s t j
    · ext j
      exact baseAdd_self (tupleEncode4 s j)
  rw [hdist]
  exact tupleEncode4_min_weight d hd

/-- Example 4.1: for every $\mathbf{x}, \mathbf{y} \in D$ with
$\mathbf{y} \neq \mathbf{x}^{rc}$, $d(\mathbf{x}^{rc}, \mathbf{y}) \ge 4$. -/
theorem exampleD4DnaCode_revComp_ne :
    ∀ x ∈ exampleD4DnaCode, ∀ y ∈ exampleD4DnaCode,
      y ≠ dnaRevComp x → 4 ≤ hammingDist (dnaRevComp x) y := by
  intro x hx y hy hne
  rw [exampleD4DnaCode_eq_range_tupleEncode4] at hx
  obtain ⟨t, rfl⟩ := hx
  have hx' : dnaRevComp (tupleEncode4 t) ∈ exampleD4DnaCode := by
    rw [exampleD4DnaCode_eq_range_tupleEncode4]
    exact ⟨revCompTuple t, (tupleEncode4_revComp t).symm⟩
  exact exampleD4DnaCode_hamming _ hx' y hy hne.symm

/-! ### GC-Weight Enumerator and $224$-Word Constant-GC Subcode -/

private def gcWeight8 (x : Fin 8 → DnaBase) : ℕ :=
  (List.finRange 8).countP fun i => x i == .C || x i == .G

private theorem finset_filter_card_eq_countP {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (p : α → Bool) :
    (l.toFinset.filter (fun i => p i = true)).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.filter_insert, List.countP_cons]
    by_cases hp : p a = true
    · have hnot : a ∉ t.toFinset.filter (fun i => p i = true) := by simp [hl.1]
      simp [hp, hnot, ih hl.2]
    · simp [hp, ih hl.2]

private theorem gcWeight_eq_gcWeight8 (x : Fin 8 → DnaBase) : gcWeight x = gcWeight8 x := by
  have hset : {i : Fin 8 | x i = .C ∨ x i = .G} =
      ↑((List.finRange 8).toFinset.filter fun i : Fin 8 => (x i == .C || x i == .G) = true) := by
    ext i
    simp [Set.mem_ofPred_eq]
  rw [gcWeight_def, hset, Set.ncard_coe_finset, gcWeight8,
    finset_filter_card_eq_countP (List.finRange 8) (List.nodup_finRange 8)]

private def tupleGcWeight (t : DnaBase × DnaBase × DnaBase × DnaBase) : ℕ :=
  gcWeight8 (tupleEncode4 t)

private theorem gcWeight_tupleEncode4 (t : DnaBase × DnaBase × DnaBase × DnaBase) :
    gcWeight (tupleEncode4 t) = tupleGcWeight t :=
  gcWeight_eq_gcWeight8 (tupleEncode4 t)

private theorem list_sum_gcWeight16 (p : DnaBase × DnaBase) :
    (allPairs.map fun q =>
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ (8 - tupleGcWeight (p.1, p.2, q.1, q.2)) *
        (X 1) ^ tupleGcWeight (p.1, p.2, q.1, q.2)).sum =
      (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 0) :
          MvPolynomial (Fin 2) ℤ) * X 0 ^ 8 +
      (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 4) :
          MvPolynomial (Fin 2) ℤ) * X 0 ^ 4 * X 1 ^ 4 +
      (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 8) :
          MvPolynomial (Fin 2) ℤ) * X 1 ^ 8 := by
  have hcases : ∀ q ∈ allPairs,
      tupleGcWeight (p.1, p.2, q.1, q.2) = 0 ∨
      tupleGcWeight (p.1, p.2, q.1, q.2) = 4 ∨
      tupleGcWeight (p.1, p.2, q.1, q.2) = 8 := by
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> decide
  generalize allPairs = l at hcases ⊢
  induction l with
  | nil => simp
  | cons q qs ih =>
    have hqs : ∀ r ∈ qs,
        tupleGcWeight (p.1, p.2, r.1, r.2) = 0 ∨
        tupleGcWeight (p.1, p.2, r.1, r.2) = 4 ∨
        tupleGcWeight (p.1, p.2, r.1, r.2) = 8 :=
      fun r hr => hcases r (List.mem_cons_of_mem q hr)
    rw [List.map_cons, List.sum_cons, ih hqs,
      List.countP_cons, List.countP_cons, List.countP_cons]
    rcases hcases q List.mem_cons_self with h0 | h4 | h8
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Nat.reduceEqDiff, beq_iff_eq,
        Nat.cast_add, Nat.cast_one]
      ring
    · simp only [h4, beq_self_eq_true, ↓reduceIte, Nat.reduceEqDiff, beq_iff_eq,
        Nat.cast_add, Nat.cast_one]
      ring
    · simp only [h8, beq_self_eq_true, ↓reduceIte, Nat.reduceEqDiff, beq_iff_eq,
        Nat.cast_add, Nat.cast_one]
      ring

private def quadEquiv :
    (DnaBase × DnaBase) × (DnaBase × DnaBase) ≃ DnaBase × DnaBase × DnaBase × DnaBase where
  toFun pq := (pq.1.1, pq.1.2, pq.2.1, pq.2.2)
  invFun t := ((t.1, t.2.1), (t.2.2.1, t.2.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

private theorem sum_allPairs {M : Type*} [AddCommMonoid M] (f : DnaBase × DnaBase → M) :
    (∑ p : DnaBase × DnaBase, f p) = (allPairs.map f).sum := by
  rw [← allPairs_toFinset, List.sum_toFinset f allPairs_nodup]

private theorem list_sum_map_natCast_mul {α R : Type*} [Semiring R] (l : List α)
    (f : α → ℕ) (c : R) :
    (l.map fun x => (f x : R) * c).sum = ((l.map f).sum : R) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
    exact (add_mul _ _ _).symm

private theorem gcWeightEnumerator_tupleEncode4 :
    (∑ t : DnaBase × DnaBase × DnaBase × DnaBase,
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ (8 - gcWeight (tupleEncode4 t)) *
        (X 1) ^ gcWeight (tupleEncode4 t)) =
      16 * X 0 ^ 8 + 224 * X 0 ^ 4 * X 1 ^ 4 + 16 * X 1 ^ 8 := by
  simp only [gcWeight_tupleEncode4]
  rw [← Equiv.sum_comp quadEquiv, Fintype.sum_prod_type]
  have hinner : ∀ p : DnaBase × DnaBase,
      (∑ q : DnaBase × DnaBase,
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ (8 - tupleGcWeight (quadEquiv (p, q))) *
          (X 1) ^ tupleGcWeight (quadEquiv (p, q))) =
      (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 0) :
          MvPolynomial (Fin 2) ℤ) * X 0 ^ 8 +
      (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 4) :
          MvPolynomial (Fin 2) ℤ) * X 0 ^ 4 * X 1 ^ 4 +
      (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 8) :
          MvPolynomial (Fin 2) ℤ) * X 1 ^ 8 := by
    intro p
    rw [sum_allPairs]
    exact list_sum_gcWeight16 p
  simp_rw [hinner]
  rw [sum_allPairs]
  have hc0 : (allPairs.map fun p =>
      allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 0)).sum = 16 := by
    decide
  have hc4 : (allPairs.map fun p =>
      allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 4)).sum = 224 := by
    decide
  have hc8 : (allPairs.map fun p =>
      allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 8)).sum = 16 := by
    decide
  have hsum0 : (allPairs.map fun p =>
      (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 0) :
        MvPolynomial (Fin 2) ℤ) * X 0 ^ 8).sum = 16 * X 0 ^ 8 := by
    rw [list_sum_map_natCast_mul, hc0]
    norm_num
  have hsum4 : (allPairs.map fun p =>
      (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 4) :
        MvPolynomial (Fin 2) ℤ) * X 0 ^ 4 * X 1 ^ 4).sum = 224 * X 0 ^ 4 * X 1 ^ 4 := by
    have hassoc : (allPairs.map fun p =>
        (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 4) :
          MvPolynomial (Fin 2) ℤ) * X 0 ^ 4 * X 1 ^ 4) =
        (allPairs.map fun p =>
          (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 4) :
            MvPolynomial (Fin 2) ℤ) * (X 0 ^ 4 * X 1 ^ 4)) := by
      refine List.map_congr_left fun p _ => mul_assoc _ _ _
    rw [hassoc, list_sum_map_natCast_mul, hc4]
    norm_num
    ring
  have hsum8 : (allPairs.map fun p =>
      (allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 8) :
        MvPolynomial (Fin 2) ℤ) * X 1 ^ 8).sum = 16 * X 1 ^ 8 := by
    rw [list_sum_map_natCast_mul, hc8]
    norm_num
  simp only [List.sum_map_add]
  rw [hsum0, hsum4, hsum8]

private theorem mem_range_f4Encode4_of_mem {c : Fin 8 → F4}
    (hc : c ∈ exampleD4LinearCode) : ∃ u, f4Encode4 u = c := by
  rw [← range_f4Encode4_eq_exampleD4LinearCode] at hc
  exact hc

private theorem f4Encode4_mem_exampleD4LinearCode (u : Fin 4 → F4) :
    f4Encode4 u ∈ exampleD4LinearCode := by
  rw [← range_f4Encode4_eq_exampleD4LinearCode]
  exact ⟨u, rfl⟩

/-- Example 4.1 (line 604): the GC-weight enumerator of $B_2^*(v)$ is
$GCW(a, b) = 16 a^8 + 224 a^4 b^4 + 16 b^8$. -/
theorem exampleD4_gcWeightEnumerator :
    gcWeightEnumerator (exampleD4LinearCode : Set (Fin 8 → F4)) =
      16 * X 0 ^ 8 + 224 * X 0 ^ 4 * X 1 ^ 4 + 16 * X 1 ^ 8 := by
  classical
  rw [gcWeightEnumerator_eq_sum_gcWeight]
  let _ : Fintype F4 := Fintype.ofFinite F4
  let hbij : (DnaBase × DnaBase × DnaBase × DnaBase) ≃
      {c : Fin 8 → F4 // c ∈ exampleD4LinearCode} :=
    { toFun := fun t => ⟨f4Encode4 (fun i => eta.symm (tuple4Equiv t i)),
        f4Encode4_mem_exampleD4LinearCode _⟩
      invFun := fun c => tuple4Equiv.symm (fun i => eta ((Classical.choose
        (mem_range_f4Encode4_of_mem c.2)) i))
      left_inv := fun t => by
        dsimp only
        have hspec := Classical.choose_spec
          (mem_range_f4Encode4_of_mem (f4Encode4_mem_exampleD4LinearCode
            (fun i => eta.symm (tuple4Equiv t i))))
        have hinj := f4Encode4_injective hspec
        have hfun : (fun i => eta ((Classical.choose
            (mem_range_f4Encode4_of_mem (f4Encode4_mem_exampleD4LinearCode
              (fun i => eta.symm (tuple4Equiv t i))))) i)) = tuple4Equiv t := by
          ext i
          rw [congrFun hinj i, Equiv.apply_symm_apply]
        rw [hfun, Equiv.symm_apply_apply]
      right_inv := fun c => by
        ext
        dsimp only
        have hspec := Classical.choose_spec (mem_range_f4Encode4_of_mem c.2)
        have heq : (fun i => eta.symm (tuple4Equiv (tuple4Equiv.symm (fun j =>
            eta ((Classical.choose (mem_range_f4Encode4_of_mem c.2)) j))) i)) =
            Classical.choose (mem_range_f4Encode4_of_mem c.2) := by
          ext i
          rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        rw [heq, hspec] }
  rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ (exampleD4LinearCode : Set (Fin 8 → F4))))]
  have hsum_eq :
      (∑ c : {c : Fin 8 → F4 // c ∈ Finset.univ.filter (· ∈ (exampleD4LinearCode : Set _))},
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ (8 - f4GcWeight c.1) * (X 1) ^ f4GcWeight c.1) =
      ∑ t : DnaBase × DnaBase × DnaBase × DnaBase,
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ (8 - gcWeight (tupleEncode4 t)) *
          (X 1) ^ gcWeight (tupleEncode4 t) := by
    let e' : (DnaBase × DnaBase × DnaBase × DnaBase) ≃
        {c : Fin 8 → F4 // c ∈ Finset.univ.filter (· ∈ (exampleD4LinearCode : Set _))} :=
      hbij.trans (Equiv.subtypeEquivRight fun c => by simp)
    rw [← Equiv.sum_comp e']
    refine Finset.sum_congr rfl fun t _ => ?_
    have hgc : f4GcWeight (e' t).1 = gcWeight (tupleEncode4 t) := by
      rw [f4GcWeight_def]
      have he1 : (e' t).1 = f4Encode4 (fun i => eta.symm (tuple4Equiv t i)) := rfl
      rw [he1, etaWord_f4Encode4]
      congr 1
      ext j
      simp [baseEncode4_tuple4Equiv]
    rw [hgc]
  rw [hsum_eq]
  exact gcWeightEnumerator_tupleEncode4

/-- The $224$-word constant-GC subcode of `exampleD4DnaCode` with $w = 4$. -/
@[nolint defsWithUnderscore]
noncomputable def exampleD4GcDnaCode : Set (Fin 8 → DnaBase) :=
  {x ∈ exampleD4DnaCode | gcWeight x = 4}

theorem exampleD4GcDnaCode_def :
    exampleD4GcDnaCode = {x ∈ exampleD4DnaCode | gcWeight x = 4} := by
  unfold exampleD4GcDnaCode
  rfl

/-- Example 4.1: `exampleD4GcDnaCode` has $224$ codewords, satisfies the
Hamming distance constraint with $d = 4$, satisfies the fixed GC-content constraint with
$w = 4$, and satisfies $d(\mathbf{x}^{rc}, \mathbf{y}) \ge 4$ for all
$\mathbf{y} \neq \mathbf{x}^{rc}$. -/
theorem exampleD4GcDnaCode_properties :
    exampleD4GcDnaCode.ncard = 224 ∧
    SatisfiesHammingConstraint exampleD4GcDnaCode 4 ∧
    SatisfiesFixedGCConstraint exampleD4GcDnaCode 4 ∧
    (∀ x ∈ exampleD4GcDnaCode, ∀ y ∈ exampleD4GcDnaCode,
      y ≠ dnaRevComp x → 4 ≤ hammingDist (dnaRevComp x) y) := by
  have hsub : exampleD4GcDnaCode ⊆ exampleD4DnaCode := fun _ hx => hx.1
  let gcFinset : Finset (DnaBase × DnaBase × DnaBase × DnaBase) :=
    Finset.univ.filter fun t => tupleGcWeight t = 4
  have himg : exampleD4GcDnaCode = tupleEncode4 '' (gcFinset : Set _) := by
    ext x
    simp only [exampleD4GcDnaCode, exampleD4DnaCode_eq_range_tupleEncode4, gcFinset,
      Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨t, rfl⟩, hw⟩
      rw [gcWeight_tupleEncode4] at hw
      exact ⟨t, hw, rfl⟩
    · rintro ⟨t, hw, rfl⟩
      rw [← gcWeight_tupleEncode4] at hw
      exact ⟨⟨t, rfl⟩, hw⟩
  have hcard_fin : gcFinset.card = 224 := by
    rw [Finset.card_filter, ← Equiv.sum_comp quadEquiv, Fintype.sum_prod_type]
    have hcount : ∀ p : DnaBase × DnaBase,
        (∑ q : DnaBase × DnaBase,
          if tupleGcWeight (quadEquiv (p, q)) = 4 then 1 else 0) =
        allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 4) := by
      intro p
      rw [sum_allPairs]
      simp only [quadEquiv, Equiv.coe_fn_mk]
      generalize allPairs = l
      induction l with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, beq_iff_eq, ih]
        by_cases h : tupleGcWeight (p.1, p.2, q.1, q.2) = 4
        · simp only [h, ↓reduceIte]
          omega
        · simp only [h, ↓reduceIte, zero_add, add_zero]
    simp_rw [hcount]
    rw [sum_allPairs]
    have hc4 : (allPairs.map fun p =>
        allPairs.countP (fun q => tupleGcWeight (p.1, p.2, q.1, q.2) == 4)).sum = 224 := by
      decide
    exact hc4
  have hcard : exampleD4GcDnaCode.ncard = 224 := by
    rw [himg, Set.ncard_image_of_injective _ tupleEncode4_injective, Set.ncard_coe_finset,
      hcard_fin]
  refine ⟨hcard, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    exact exampleD4DnaCode_hamming x (hsub hx) y (hsub hy) hne
  · intro _ hx
    exact hx.2
  · intro x hx y hy hne
    exact exampleD4DnaCode_revComp_ne x (hsub hx) y (hsub hy) hne

/-! ### Formal Counterexamples Documented in `README.md#formalization-notes` -/

private theorem tupleEncode4_TTTT :
    tupleEncode4 (.G, .A, .A, .G) = fun _ => .T := by
  ext j
  fin_cases j <;> rfl

private theorem tupleEncode4_ACGT :
    tupleEncode4 (.T, .C, .T, .C) = ![.A, .C, .G, .T, .A, .C, .G, .T] := by
  ext j
  fin_cases j <;> decide

/-- Membership of `ACGTACGT` in `exampleD4DnaCode`. -/
theorem acgt_mem_exampleD4DnaCode :
    (![.A, .C, .G, .T, .A, .C, .G, .T] : Fin 8 → DnaBase) ∈ exampleD4DnaCode := by
  rw [exampleD4DnaCode_eq_range_tupleEncode4, ← tupleEncode4_ACGT]
  exact ⟨_, rfl⟩

/-- Counterexample to strict self-reverse-complement inequality in Example 4.1 (line 548):
both `AAAAAAAA` and `TTTTTTTT` belong to `exampleD4DnaCode` (giving `x ≠ y` with
`dnaRevComp x = y`), and `ACGTACGT` is a self-reverse-complement codeword (`dnaRevComp x = x`). -/
theorem errata_exampleD4_revComp_self_pair :
    (∃ x ∈ exampleD4DnaCode, ∃ y ∈ exampleD4DnaCode,
      x ≠ y ∧ dnaRevComp x = y ∧ hammingDist (dnaRevComp x) y = 0) ∧
    (∃ x ∈ exampleD4DnaCode, dnaRevComp x = x ∧ hammingDist (dnaRevComp x) x = 0) := by
  rw [exampleD4DnaCode_eq_range_tupleEncode4]
  refine ⟨?_, ?_⟩
  · refine ⟨tupleEncode4 (.A, .A, .A, .A), ⟨_, rfl⟩,
      tupleEncode4 (.G, .A, .A, .G), ⟨_, rfl⟩, ?_, ?_, ?_⟩
    · rw [tupleEncode4_TTTT]
      intro h
      exact absurd (congrFun h 0) (by decide)
    · rw [tupleEncode4_TTTT]
      ext j
      fin_cases j <;> rfl
    · rw [tupleEncode4_TTTT]
      decide
  · refine ⟨tupleEncode4 (.T, .C, .T, .C), ⟨_, rfl⟩, ?_, ?_⟩
    · rw [tupleEncode4_ACGT]
      ext j
      fin_cases j <;> decide
    · rw [tupleEncode4_ACGT]
      decide

/-- Counterexample to full $G^k$-product invariance of arbitrary quasi-$G$-codes (lines 222--226):
for $G = D_2 \cong C_2$, $k = 2$, and $R = \mathbb{F}_2$, the $4$-word diagonal repetition code
is a quasi-$G$-code of index $2$, yet is not invariant under $(sr(0), 1) \in G^2$. -/
theorem errata_quasiGroup_not_full_product_invariant :
    ∃ D : Set (DihedralGroup 1 × Fin 2 → ZMod 2),
      IsQuasiGroupCode (DihedralGroup 1) 2 D ∧
      ∃ (gTuple : Fin 2 → DihedralGroup 1), ∃ y ∈ (fun x : DihedralGroup 1 × Fin 2 → ZMod 2 =>
        fun q : Fin 2 × DihedralGroup 1 => x (q.2, q.1)) '' D,
        (fun q : Fin 2 × DihedralGroup 1 => y (q.1, gTuple q.1 * q.2)) ∉
          (fun x : DihedralGroup 1 × Fin 2 → ZMod 2 =>
            fun q : Fin 2 × DihedralGroup 1 => x (q.2, q.1)) '' D := by
  let D : Set (DihedralGroup 1 × Fin 2 → ZMod 2) :=
    {x | x (.r 0, 0) = x (.sr 0, 1) ∧ x (.r 0, 1) = x (.sr 0, 0)}
  refine ⟨D, ?_, ![.sr 0, .r 0], ?_⟩
  · intro h x hx
    have hcases : h = .r 0 ∨ h = .sr 0 := by
      rcases h with i | i <;> fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with rfl | rfl
    · have hr0 : ∀ g : DihedralGroup 1, DihedralGroup.r 0 * g = g := by decide
      simpa [D, hr0] using hx
    · have hsr0 : DihedralGroup.sr (0 : ZMod 1) * DihedralGroup.r 0 = DihedralGroup.sr 0 := by
        decide
      have hsr1 : DihedralGroup.sr (0 : ZMod 1) * DihedralGroup.sr 0 = DihedralGroup.r 0 := by
        decide
      simp only [D, Set.mem_ofPred_eq, hsr0, hsr1] at hx ⊢
      exact ⟨hx.2.symm, hx.1.symm⟩
  · let x₀ : DihedralGroup 1 × Fin 2 → ZMod 2 :=
      fun p => if p.1 = .r 0 ∧ p.2 = 0 ∨ p.1 = .sr 0 ∧ p.2 = 1 then 1 else 0
    have hx₀ : x₀ ∈ D := by
      dsimp [D, x₀]
      decide
    refine ⟨fun q => x₀ (q.2, q.1), ⟨x₀, hx₀, rfl⟩, ?_⟩
    rintro ⟨x₁, hx₁, hEq⟩
    have h0 : x₁ (.r 0, 0) = 0 := by
      have h := congrFun hEq (0, .r 0)
      dsimp only [Matrix.cons_val_zero] at h
      have hval : x₀ (DihedralGroup.sr 0 * DihedralGroup.r 0, 0) = 0 := by
        dsimp [x₀]
        decide
      exact h.trans hval
    have h1 : x₁ (.sr 0, 1) = 1 := by
      have h := congrFun hEq (1, .sr 0)
      dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
      have hval : x₀ (DihedralGroup.r 0 * DihedralGroup.sr 0, 1) = 1 := by
        dsimp [x₀]
      exact h.trans hval
    exact zero_ne_one (h0.symm.trans (hx₁.1.trans h1))

/-- Explicit $4 \times 4$ Hurley matrix over $\mathbb{F}_2[D_4]$ under `dihedralFixedOrdering 2`
for the element $\sum_{i=0}^3 a_i g_i$. -/
private def hurleyMat4 (a : Fin 4 → ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun r c =>
    match r.val, c.val with
    | 0, 0 => a 0 | 0, 1 => a 1 | 0, 2 => a 2 | 0, 3 => a 3
    | 1, 0 => a 1 | 1, 1 => a 0 | 1, 2 => a 3 | 1, 3 => a 2
    | 2, 0 => a 2 | 2, 1 => a 3 | 2, 2 => a 0 | 2, 3 => a 1
    | 3, 0 => a 3 | 3, 1 => a 2 | 3, 2 => a 1 | 3, 3 => a 0
    | _, _ => 0

private theorem hurleyMatrix_dihedral2_eq_hurleyMat4
    (w : MonoidAlgebra (ZMod 2) (DihedralGroup 2)) :
    hurleyMatrix (dihedralFixedOrdering 2).toEquiv w =
      hurleyMat4 (fun i => w.coeff ((dihedralFixedOrdering 2).toEquiv i)) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    · simp only [hurleyMatrix_apply, hurleyMat4, dihedral2_toEquiv_eq, dihedral2Elem]
      exact congrArg w.coeff (by decide)

private def linComb4 (a c : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  c 0 • (hurleyMat4 a).row 0 + c 1 • (hurleyMat4 a).row 1 +
    c 2 • (hurleyMat4 a).row 2 + c 3 • (hurleyMat4 a).row 3

private theorem span_hurleyMat4_eq_range (a : Fin 4 → ZMod 2) :
    (Submodule.span (ZMod 2) (Set.range (hurleyMat4 a).row) : Set (Fin 4 → ZMod 2)) =
      Set.range (linComb4 a) := by
  apply le_antisymm
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      fin_cases i
      · exact ⟨![1, 0, 0, 0], by simp [linComb4]⟩
      · exact ⟨![0, 1, 0, 0], by simp [linComb4]⟩
      · exact ⟨![0, 0, 1, 0], by simp [linComb4]⟩
      · exact ⟨![0, 0, 0, 1], by simp [linComb4]⟩
    | zero => exact ⟨0, by simp [linComb4]⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨c, rfl⟩
      rcases ih2 with ⟨d, rfl⟩
      refine ⟨c + d, ?_⟩
      simp only [linComb4, Pi.add_apply, add_smul]
      abel
    | smul r _ _ ih =>
      rcases ih with ⟨c, rfl⟩
      refine ⟨r • c, ?_⟩
      simp only [linComb4, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]
  · rintro _ ⟨c, rfl⟩
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)

private theorem two_pow_finrank_span_hurleyMat4 (a : Fin 4 → ZMod 2) :
    2 ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (hurleyMat4 a).row)) =
      ((Finset.univ : Finset (Fin 4 → ZMod 2)).image (linComb4 a)).card := by
  let S := Submodule.span (ZMod 2) (Set.range (hurleyMat4 a).row)
  have hcard1 : Nat.card S = 2 ^ Module.finrank (ZMod 2) S := by
    rw [Nat.card_congr (Module.finBasis (ZMod 2) S).repr.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_finsupp, Fintype.card_fin, ZMod.card]
  have hcard2 : Nat.card S =
      ((Finset.univ : Finset (Fin 4 → ZMod 2)).image (linComb4 a)).card := by
    have hset : (S : Set (Fin 4 → ZMod 2)) =
        ↑((Finset.univ : Finset (Fin 4 → ZMod 2)).image (linComb4 a)) := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact span_hurleyMat4_eq_range a
    change Nat.card (S : Set (Fin 4 → ZMod 2)) = _
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact hcard1.symm.trans hcard2

/-- Counterexample to principal-ideal closure under orthogonal duality (lines 207--209):
over $\mathbb{F}_2[D_4]$ ($k = 1$), the all-ones group ring element $v$ generates a $1$-dimensional
group code whose orthogonal has dimension $3$, whereas no single element $w \in \mathbb{F}_2[D_4]$
generates a $3$-dimensional group code. -/
theorem errata_principal_orthogonal_counterexample :
    let v : MonoidAlgebra (ZMod 2) (DihedralGroup 2) :=
      ∑ i : Fin 4, MonoidAlgebra.single ((dihedralFixedOrdering 2).toEquiv i) 1
    Module.finrank (ZMod 2) (groupCode (dihedralFixedOrdering 2).toEquiv v) = 1 ∧
    ∀ w : MonoidAlgebra (ZMod 2) (DihedralGroup 2),
      Module.finrank (ZMod 2) (groupCode (dihedralFixedOrdering 2).toEquiv w) ≠ 3 := by
  dsimp only
  have hnot8 : ∀ a : Fin 4 → ZMod 2,
      ((Finset.univ : Finset (Fin 4 → ZMod 2)).image (linComb4 a)).card ≠ 8 := by
    decide
  refine ⟨?_, ?_⟩
  · set v : MonoidAlgebra (ZMod 2) (DihedralGroup 2) :=
      ∑ i : Fin 4, MonoidAlgebra.single ((dihedralFixedOrdering 2).toEquiv i) 1
    have hvcoeff :
        (fun i : Fin 4 => v.coeff ((dihedralFixedOrdering 2).toEquiv i)) = fun _ => 1 := by
      ext i
      fin_cases i <;>
        simp [v, Fin.sum_univ_four, MonoidAlgebra.coeff_single]
    have hpow :
        2 ^ Module.finrank (ZMod 2) (groupCode (dihedralFixedOrdering 2).toEquiv v) = 2 ^ 1 := by
      rw [groupCode_def, hurleyMatrix_dihedral2_eq_hurleyMat4, hvcoeff,
        two_pow_finrank_span_hurleyMat4]
      decide
    exact Nat.pow_right_injective (by omega) hpow
  · intro w hdim
    have hpow := two_pow_finrank_span_hurleyMat4
      (fun i => w.coeff ((dihedralFixedOrdering 2).toEquiv i))
    rw [← hurleyMatrix_dihedral2_eq_hurleyMat4, ← groupCode_def, hdim] at hpow
    exact hnot8 _ hpow.symm

end Papers.arxiv_2108_02033
