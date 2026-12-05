module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang,
   "Centers of multilinear forms and applications", arXiv:2110.07915,
   https://arxiv.org/abs/2110.07915, DOI: https://doi.org/10.1016/j.laa.2023.05.012. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2110_07915.MatrixSliceCenter

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Universal Central Forms and Zariski Openness/Density of Central Multilinear Maps

Given a `d`-linear map `Θ : (Fin d → V) →ₘₗ[k] T` (`3 ≤ d`), this module constructs an
unconditional central jointly nondegenerate `d`-linear form over every field, proves Zariski
openness over every field and openness/density over infinite fields for nontrivial spaces, and
provides compiling disproofs for Errata 1b–1d.

## Main declarations

* `Papers.arxiv_2110_07915.universalCentralForm`,
  `Papers.arxiv_2110_07915.isCentral_universalCentralForm`,
  `Papers.arxiv_2110_07915.isJointNondegenerate_universalCentralForm`,
  `Papers.arxiv_2110_07915.exists_isCentral_and_isJointNondegenerate`,
  `Papers.arxiv_2110_07915.exists_isCentral_and_isJointNondegenerate_form`.
* `Papers.arxiv_2110_07915.isOpen_zariski_setOf_isCentral`,
  `Papers.arxiv_2110_07915.dense_zariski_setOf_isCentral`,
  `Papers.arxiv_2110_07915.isOpen_and_dense_zariski_setOf_isCentral`,
  `Papers.arxiv_2110_07915.isOpen_and_dense_zariski_setOf_isCentral_form`,
  `Papers.arxiv_2110_07915.IsJointNondegenerate.isOpen_and_dense_zariski_setOf_isCentral`.
* `Papers.arxiv_2110_07915.not_dense_zariski_setOf_isCentral_subsingleton_domain`,
  `Papers.arxiv_2110_07915.not_dense_zariski_setOf_isCentral_subsingleton_codomain`,
  `Papers.arxiv_2110_07915.not_dense_zariski_setOf_isCentral_zmod5`.

## Source correspondence

Corresponds to `main.tex`:
* `\label{s}`: `Papers.arxiv_2110_07915.universalCentralForm`,
  `Papers.arxiv_2110_07915.exists_isCentral_and_isJointNondegenerate`.
* `\label{cod}`, `\label{mcd}` (4): `Papers.arxiv_2110_07915.isOpen_zariski_setOf_isCentral_form`,
  `Papers.arxiv_2110_07915.isOpen_and_dense_zariski_setOf_isCentral_form`,
  `Papers.arxiv_2110_07915.isOpen_zariski_setOf_isCentral`,
  `Papers.arxiv_2110_07915.isOpen_and_dense_zariski_setOf_isCentral`,
  `Papers.arxiv_2110_07915.IsJointNondegenerate.isOpen_and_dense_zariski_setOf_isCentral`.

## Formalization notes

1. **Note 1b (`\label{cod}`, `\label{mcd}` (4), `dim V = 0`)**: central locus is `∅`
   (`not_dense_zariski_setOf_isCentral_subsingleton_domain`); repaired by `[Nontrivial V]`.
2. **Note 1c (`\label{mcd}` (4), `dim T = 0`, `dim V ≥ 2`)**: `0` is non-central, central
   locus is `∅` (`not_dense_zariski_setOf_isCentral_subsingleton_codomain`); repaired by
   `[Nontrivial T]` or a jointly nondegenerate witness.
3. **Note 1d (`\label{cod}`, `\label{mcd}` (4) over finite fields)**: every set is closed in
   `Module.zariskiTopology` over a finite field, so central maps are not dense over `ZMod 5`
   (`not_dense_zariski_setOf_isCentral_zmod5`). Openness is unconditional; needs `[Infinite k]`.
-/

@[expose] public section

namespace Papers.arxiv_2110_07915

open MultilinearMap

/-! ### 3. Universal central jointly nondegenerate form over every field -/

section UniversalCentralForm

/-- Unconditional central jointly nondegenerate `d`-linear form on `kⁿ` (`3 ≤ d`, `1 ≤ n`) over
every field `k` (arbitrary characteristic and finite or infinite cardinality). For `n = 1` it is
`v ↦ ∏ r, v r 0`; for `2 ≤ n` its `(1, 2)`-slices along `v 0 = e₀` and `v 0 = e₁` are the identity
matrix `I_n` and the superdiagonal nilpotent shift matrix `N_n`. -/
def universalCentralForm (k : Type*) [Field k] (d n : ℕ) : (Fin d → (Fin n → k)) →ₘₗ[k] k :=
  if n < 2 then (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap (fun _ ↦ coordOrZero 0)
  else (∑ a : Fin n, (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
        (fun r ↦ if r.1 = 0 then coordOrZero 0 else if r.1 = 1 then LinearMap.proj a
          else if r.1 = 2 then LinearMap.proj a else coordOrZero 0)) +
      (∑ a : Fin (n - 1), (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
        (fun r ↦ if r.1 = 0 then coordOrZero 1 else if r.1 = 1 then coordOrZero a.1
          else if r.1 = 2 then coordOrZero (a.1 + 1) else coordOrZero 0))

theorem universalCentralForm_def (k : Type*) [Field k] (d n : ℕ) :
    universalCentralForm k d n = if n < 2 then
        (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap (fun _ ↦ coordOrZero 0)
      else (∑ a : Fin n, (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
          (fun r ↦ if r.1 = 0 then coordOrZero 0 else if r.1 = 1 then LinearMap.proj a
            else if r.1 = 2 then LinearMap.proj a else coordOrZero 0)) +
        (∑ a : Fin (n - 1), (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
          (fun r ↦ if r.1 = 0 then coordOrZero 1 else if r.1 = 1 then coordOrZero a.1
            else if r.1 = 2 then coordOrZero (a.1 + 1) else coordOrZero 0)) := rfl

/-- Evaluation of `universalCentralForm k d n` when `n = 1`. -/
theorem universalCentralForm_apply_of_eq_one {k : Type*} [Field k] {d n : ℕ} (hn : n = 1)
    (v : Fin d → (Fin n → k)) :
    universalCentralForm k d n v = ∏ r : Fin d, v r ⟨0, by omega⟩ := by
  simp only [universalCentralForm, show n < 2 by omega, ↓reduceIte, compLinearMap_apply,
    mkPiAlgebra_apply]
  refine Finset.prod_congr rfl fun r _ ↦ coordOrZero_apply_lt (by omega : 0 < n) (v r)

/-- Evaluation of `universalCentralForm k d n` when `3 ≤ d` and `2 ≤ n`. -/
theorem universalCentralForm_apply_of_two_le {k : Type*} [Field k] {d n : ℕ} (hd : 3 ≤ d)
    (hn : 2 ≤ n) (v : Fin d → (Fin n → k)) :
    universalCentralForm k d n v =
      (v ⟨0, by omega⟩ ⟨0, by omega⟩ * ∑ a : Fin n, v ⟨1, by omega⟩ a * v ⟨2, by omega⟩ a +
        v ⟨0, by omega⟩ ⟨1, by omega⟩ * ∑ a : Fin (n - 1),
          v ⟨1, by omega⟩ ⟨a.1, by omega⟩ * v ⟨2, by omega⟩ ⟨a.1 + 1, by omega⟩) *
        ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1), v r ⟨0, by omega⟩ := by
  have hnlt : ¬ n < 2 := by omega
  let tail := ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1), v r ⟨0, by omega⟩
  have hI (a : Fin n) : (∏ r : Fin d, (if r.1 = 0 then coordOrZero 0
      else if r.1 = 1 then LinearMap.proj a else if r.1 = 2 then LinearMap.proj a
      else coordOrZero 0) (v r)) =
      v ⟨0, by omega⟩ ⟨0, by omega⟩ * (v ⟨1, by omega⟩ a * v ⟨2, by omega⟩ a) * tail := by
    rw [prod_fin_three_if_apply hd]; simp [coordOrZero_apply_lt (by omega : 0 < n), mul_assoc, tail]
  have hN (a : Fin (n - 1)) : (∏ r : Fin d, (if r.1 = 0 then coordOrZero 1
      else if r.1 = 1 then coordOrZero a.1 else if r.1 = 2 then coordOrZero (a.1 + 1)
      else coordOrZero 0) (v r)) = v ⟨0, by omega⟩ ⟨1, by omega⟩ *
        (v ⟨1, by omega⟩ ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.sub_le n 1)⟩ *
          v ⟨2, by omega⟩ ⟨a.1 + 1, Nat.add_lt_of_lt_sub a.2⟩) * tail := by
    rw [prod_fin_three_if_apply hd, coordOrZero_apply_lt (by omega : 1 < n),
      coordOrZero_apply_lt (Nat.lt_of_lt_of_le a.2 (Nat.sub_le n 1)),
      coordOrZero_apply_lt (Nat.add_lt_of_lt_sub a.2),
      show (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1), coordOrZero 0 (v r)) = tail from
        Finset.prod_congr rfl fun r _ ↦ coordOrZero_apply_lt (by omega : 0 < n) (v r)]
    ring
  simp only [universalCentralForm, hnlt, ↓reduceIte, add_apply, sum_apply, compLinearMap_apply,
    mkPiAlgebra_apply]
  simp_rw [hI, hN, ← Finset.sum_mul, ← Finset.mul_sum, ← add_mul]; rfl

private theorem eq_scalar_of_transpose_eq_and_comm_shift {k : Type*} [CommRing k] {n : ℕ}
    (hn : 2 ≤ n) {X : Matrix (Fin n) (Fin n) k} (hsym : X.transpose = X)
    (hcomm : X * Matrix.of (fun i j : Fin n ↦ if j.1 = i.1 + 1 then (1 : k) else 0) =
      Matrix.of (fun i j : Fin n ↦ if j.1 = i.1 + 1 then (1 : k) else 0) * X) :
    X = algebraMap k (Matrix (Fin n) (Fin n) k) (X ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  let N : Matrix (Fin n) (Fin n) k :=
    Matrix.of fun i j : Fin n ↦ if j.1 = i.1 + 1 then (1 : k) else 0
  have hXN_zero (i : Fin n) : (X * N) i ⟨0, by omega⟩ = 0 := by simp [N, Matrix.mul_apply]
  have hXN_succ (i : Fin n) (b : ℕ) (hb : b + 1 < n) :
      (X * N) i ⟨b + 1, hb⟩ = X i ⟨b, by omega⟩ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨b, by omega⟩ (fun a _ hab ↦ by
      have hba : b ≠ a.1 := fun h ↦ hab (Fin.ext h.symm)
      simp [N, hba]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [N]
  have hNX_lt (a : ℕ) (ha : a + 1 < n) (j : Fin n) :
      (N * X) ⟨a, by omega⟩ j = X ⟨a + 1, ha⟩ j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨a + 1, ha⟩ (fun b _ hba ↦ by
      simp [N, show b.1 ≠ a + 1 from fun hv ↦ hba (Fin.ext hv)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [N]
  have hcol0 (a : ℕ) (ha : a + 1 < n) : X ⟨a + 1, ha⟩ ⟨0, by omega⟩ = 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M ⟨a, by omega⟩ ⟨0, by omega⟩) hcomm
    change (X * N) ⟨a, by omega⟩ ⟨0, by omega⟩ = (N * X) ⟨a, by omega⟩ ⟨0, by omega⟩ at h
    rw [hXN_zero, hNX_lt a ha] at h; exact h.symm
  have hrow0 (b : ℕ) (hb : b + 1 < n) : X ⟨0, by omega⟩ ⟨b + 1, hb⟩ = 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M ⟨0, by omega⟩ ⟨b + 1, hb⟩) hsym
    simpa [Matrix.transpose_apply] using h.symm.trans (hcol0 b hb)
  have hshift (a b : ℕ) (ha : a + 1 < n) (hb : b + 1 < n) :
      X ⟨a + 1, ha⟩ ⟨b + 1, hb⟩ = X ⟨a, by omega⟩ ⟨b, by omega⟩ := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M ⟨a, by omega⟩ ⟨b + 1, hb⟩) hcomm
    change (X * N) ⟨a, by omega⟩ ⟨b + 1, hb⟩ = (N * X) ⟨a, by omega⟩ ⟨b + 1, hb⟩ at h
    rw [hXN_succ ⟨a, by omega⟩ b hb, hNX_lt a ha] at h; exact h.symm
  have hentry : ∀ (a : ℕ) (ha : a < n) (b : ℕ) (hb : b < n),
      X ⟨a, ha⟩ ⟨b, hb⟩ = if a = b then X ⟨0, by omega⟩ ⟨0, by omega⟩ else 0 := by
    intro a; induction a with
    | zero => intro ha b hb; cases b <;> simp [hrow0]
    | succ a' ih => intro ha b hb; cases b with
      | zero => simp [hcol0 a' ha]
      | succ b' => rw [hshift a' b' ha hb, ih (by omega) b' (by omega)]; simp
  ext ⟨a, ha⟩ ⟨b, hb⟩; rw [hentry a ha b hb]
  rcases eq_or_ne a b with rfl | hab
  · simp [Algebra.algebraMap_eq_smul_one]
  · have hfin : (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Fin.val h)
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hfin, hab]

private lemma universalCentralForm_slice_aux (k : Type*) [Field k] {d n : ℕ} (hd : 3 ≤ d)
    (hn : 2 ≤ n) (c i j : Fin n) :
    let r : Fin d := ⟨1, by omega⟩; let s : Fin d := ⟨2, by omega⟩
    let m₀ : Fin d → Fin n := Function.update (fun _ ↦ ⟨0, by omega⟩) ⟨0, by omega⟩ c
    sliceMatrix (universalCentralForm k d n) r s m₀ i j =
      (if c = ⟨0, by omega⟩ then (if i = j then (1 : k) else 0) else 0) +
        (if c = ⟨1, by omega⟩ then (if j.1 = i.1 + 1 then (1 : k) else 0) else 0) := by
  intro r s m₀; rw [sliceMatrix_apply_piSingle, universalCentralForm_apply_of_two_le hd hn]
  have hrs : r ≠ s := by simp [Fin.ext_iff, r, s]
  let m' := Function.update (Function.update m₀ r i) s j
  have hm0 : m' ⟨0, by omega⟩ = c := by
    simp [m', m₀, show (⟨0, by omega⟩ : Fin d) ≠ r by simp [Fin.ext_iff, r],
      show (⟨0, by omega⟩ : Fin d) ≠ s by simp [Fin.ext_iff, s]]
  have hm1 : m' ⟨1, by omega⟩ = i := by simp [m', Function.update_of_ne hrs, r]
  have hm2 : m' ⟨2, by omega⟩ = j := by simp [m', s]
  have htail : (∏ t ∈ Finset.univ.filter (fun t : Fin d ↦ 3 ≤ t.1),
      (Pi.single (m' t) 1 : Fin n → k) ⟨0, by omega⟩) = 1 :=
    Finset.prod_eq_one fun t ht ↦ by
      have ht3 : 3 ≤ t.1 := (Finset.mem_filter.mp ht).2
      simp [m', m₀, show t ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff]; omega,
        show t ≠ r by simp [Fin.ext_iff, r]; omega, show t ≠ s by simp [Fin.ext_iff, s]; omega]
  change (_ * ∏ t ∈ Finset.univ.filter (fun t : Fin d ↦ 3 ≤ t.1),
    (Pi.single (m' t) 1 : Fin n → k) ⟨0, by omega⟩) = _
  rw [htail, mul_one]
  change (Pi.single (m' ⟨0, by omega⟩) 1 : Fin n → k) ⟨0, by omega⟩ *
      ∑ a : Fin n, (Pi.single (m' ⟨1, by omega⟩) 1 : Fin n → k) a *
        (Pi.single (m' ⟨2, by omega⟩) 1 : Fin n → k) a +
      (Pi.single (m' ⟨0, by omega⟩) 1 : Fin n → k) ⟨1, by omega⟩ *
        ∑ a : Fin (n - 1), (Pi.single (m' ⟨1, by omega⟩) 1 : Fin n → k) ⟨a.1, by omega⟩ *
          (Pi.single (m' ⟨2, by omega⟩) 1 : Fin n → k) ⟨a.1 + 1, by omega⟩ = _
  rw [hm0, hm1, hm2]
  have hc0 (x : Fin n) : (Pi.single c (1 : k) : Fin n → k) x = if c = x then 1 else 0 := by
    rcases eq_or_ne c x with rfl | hne <;> simp [Pi.single_eq_of_ne, Ne.symm, *]
  have hsumI : (∑ a : Fin n, (Pi.single i (1 : k) : Fin n → k) a *
      (Pi.single j 1 : Fin n → k) a) = if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [Pi.single_eq_of_ne hai])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rcases eq_or_ne i j with rfl | hij <;> simp [Pi.single_eq_of_ne, *]
  have hsumN : (∑ a : Fin (n - 1), (Pi.single i (1 : k) : Fin n → k) ⟨a.1, by omega⟩ *
      (Pi.single j 1 : Fin n → k) ⟨a.1 + 1, by omega⟩) = if j.1 = i.1 + 1 then 1 else 0 := by
    rcases lt_or_ge (i.1 + 1) n with hi_lt | hi_ge
    · rw [Finset.sum_eq_single ⟨i.1, by omega⟩ (fun a _ hai ↦ by
        have hne : (⟨a.1, by omega⟩ : Fin n) ≠ i := fun hv ↦
          hai (Fin.ext (by simpa [Fin.ext_iff] using hv))
        simp [Pi.single_eq_of_ne hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      rcases eq_or_ne j ⟨i.1 + 1, hi_lt⟩ with rfl | hji
      · simp
      · have hne' : j.1 ≠ i.1 + 1 := fun hv ↦ hji (Fin.ext hv)
        simp [Pi.single_eq_of_ne hji.symm, hne']
    · rw [ite_eq_right (fun h ↦ absurd h (by omega : j.1 ≠ i.1 + 1))]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [Pi.single_eq_of_ne (fun hv ↦ by
        have : a.1 = i.1 := congrArg Fin.val hv; omega : (⟨a.1, by omega⟩ : Fin n) ≠ i)]
  rw [hc0, hc0, hsumI, hsumN]; split_ifs <;> simp

/-- Over every field `k`, every `3 ≤ d`, and every `1 ≤ n`, `universalCentralForm k d n` is
central. -/
theorem isCentral_universalCentralForm {k : Type*} [Field k] {d n : ℕ} (hd : 3 ≤ d)
    (hn : 1 ≤ n) : IsCentral (universalCentralForm k d n) hd := by
  have _ : Nontrivial (Fin n → k) :=
    ⟨0, Pi.single ⟨0, hn⟩ 1, fun h ↦ one_ne_zero (congrFun h ⟨0, hn⟩).symm⟩
  rcases lt_or_ge n 2 with hn1 | hn2
  · have hn_eq : n = 1 := by omega
    rw [isCentral_iff_finrank_centerSubmodule_eq_one _ hd]
    have hle : Module.finrank k (centerSubmodule (universalCentralForm k d n)) ≤ 1 :=
      (Submodule.finrank_le _).trans_eq <| by
        rw [Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin, hn_eq]
    have hpos : 0 < Module.finrank k (centerSubmodule (universalCentralForm k d n)) := by
      have _ : Nontrivial (centerSubmodule (universalCentralForm k d n)) :=
        ⟨⟨1, one_mem_centerSubmodule _⟩, ⟨0, Submodule.zero_mem _⟩, fun h10 ↦ by
          simpa using congrArg (fun f : centerSubmodule (universalCentralForm k d n) ↦
            f.1 (Pi.single ⟨0, hn⟩ 1) ⟨0, hn⟩) h10⟩
      exact Module.finrank_pos (R := k) (M := centerSubmodule (universalCentralForm k d n))
    omega
  · rw [isCentral_iff_center_eq_bot _ hd, eq_bot_iff]; intro φ hφ
    let X := LinearMap.toMatrix' φ; let r : Fin d := ⟨1, by omega⟩; let s : Fin d := ⟨2, by omega⟩
    have hrs : r ≠ s := by simp [Fin.ext_iff, r, s]
    have h01_fin : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    let m₀ : Fin d → Fin n := Function.update (fun _ ↦ ⟨0, by omega⟩) ⟨0, by omega⟩ ⟨0, by omega⟩
    let m₁ : Fin d → Fin n := Function.update (fun _ ↦ ⟨0, by omega⟩) ⟨0, by omega⟩ ⟨1, by omega⟩
    have hslice0 : sliceMatrix (universalCentralForm k d n) r s m₀ = 1 := by
      ext i j; simpa [m₀, r, s, h01_fin, Matrix.one_apply] using
        universalCentralForm_slice_aux k hd hn2 ⟨0, by omega⟩ i j
    have hslice1 : sliceMatrix (universalCentralForm k d n) r s m₁ =
        Matrix.of (fun i j : Fin n ↦ if j.1 = i.1 + 1 then (1 : k) else 0) := by
      ext i j; simpa [m₁, r, s, h01_fin.symm] using
        universalCentralForm_slice_aux k hd hn2 ⟨1, by omega⟩ i j
    have hsym : X.transpose = X := by
      have h0 := transpose_mul_sliceMatrix_eq_mul_of_mem_center hφ hrs m₀
      change X.transpose * _ = _ * X at h0; simpa [hslice0] using h0
    have hcomm : X * Matrix.of (fun i j : Fin n ↦ if j.1 = i.1 + 1 then (1 : k) else 0) =
        Matrix.of (fun i j : Fin n ↦ if j.1 = i.1 + 1 then (1 : k) else 0) * X := by
      have h1 := transpose_mul_sliceMatrix_eq_mul_of_mem_center hφ hrs m₁
      change X.transpose * _ = _ * X at h1; rwa [hslice1, hsym] at h1
    exact mem_bot_of_toMatrix'_eq_algebraMap
      (eq_scalar_of_transpose_eq_and_comm_shift hn2 hsym hcomm)

/-- Over every field `k`, every `3 ≤ d`, and every `1 ≤ n`, `universalCentralForm k d n` is jointly
nondegenerate. -/
theorem isJointNondegenerate_universalCentralForm {k : Type*} [Field k] {d n : ℕ} (hd : 3 ≤ d)
    (hn : 1 ≤ n) : IsJointNondegenerate (universalCentralForm k d n) := by
  rw [isJointNondegenerate_iff]; intro u hu
  rcases lt_or_ge n 2 with hn1 | hn2
  · have h0 := hu ⟨0, by omega⟩ (fun _ ↦ Pi.single ⟨0, hn⟩ 1)
    rw [universalCentralForm_apply_of_eq_one (by omega : n = 1),
      prod_fin_split_two (by omega)] at h0
    have htail : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 2 ≤ r.1), Function.update
        (fun _ : Fin d ↦ (Pi.single ⟨0, hn⟩ 1 : Fin n → k)) ⟨0, by omega⟩ u r ⟨0, by omega⟩) =
        1 := Finset.prod_eq_one fun r hr ↦ by
      have hr2 : 2 ≤ r.1 := (Finset.mem_filter.mp hr).2
      simp [show r ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff]; omega]
    rw [htail, mul_one] at h0
    simp only [Function.update_self, Function.update_of_ne (by simp [Fin.ext_iff] :
      (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩), Pi.single_eq_same, mul_one] at h0
    ext ⟨i, hi⟩; obtain rfl : i = 0 := by omega
    simpa [Pi.zero_apply] using h0
  · ext i
    let r₀ : Fin d := ⟨0, by omega⟩; let r₁ : Fin d := ⟨1, by omega⟩
    let r₂ : Fin d := ⟨2, by omega⟩
    let v : Fin d → (Fin n → k) :=
      Function.update (fun _ ↦ Pi.single ⟨0, by omega⟩ 1) r₂ (Pi.single i 1)
    have hv := hu r₁ v; rw [universalCentralForm_apply_of_two_le hd hn2] at hv
    have hv0 : Function.update v r₁ u r₀ = Pi.single ⟨0, by omega⟩ 1 := by
      simp [v, Function.update_of_ne (by simp [Fin.ext_iff, r₀, r₁] : r₀ ≠ r₁),
        Function.update_of_ne (by simp [Fin.ext_iff, r₂, r₀] : r₀ ≠ r₂)]
    have hv1 : Function.update v r₁ u r₁ = u := by simp
    have hv2 : Function.update v r₁ u r₂ = Pi.single i 1 := by
      simp [v, Function.update_of_ne (by simp [Fin.ext_iff, r₂, r₁] : r₂ ≠ r₁)]
    have htail : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1),
        Function.update v r₁ u r ⟨0, by omega⟩) = 1 :=
      Finset.prod_eq_one fun r hr ↦ by
        have hr3 : 3 ≤ r.1 := (Finset.mem_filter.mp hr).2
        simp [v, show r ≠ r₁ by simp [Fin.ext_iff, r₁]; omega,
          show r ≠ r₂ by simp [Fin.ext_iff, r₂]; omega]
    change (_ * ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1),
      Function.update v r₁ u r ⟨0, by omega⟩) = 0 at hv
    rw [htail, mul_one, hv0, hv1, hv2] at hv
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by simp [Fin.ext_iff] :
      (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩), one_mul, zero_mul, add_zero] at hv
    rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [Pi.single_eq_of_ne hai])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hv
    simpa using hv

/-- Over every field `k`, for every nontrivial finite-dimensional vector space `V`, every nontrivial
`k`-module `T`, and every `3 ≤ d`, there exists a central jointly nondegenerate `d`-linear map
`Θ : (Fin d → V) →ₘₗ[k] T`. -/
theorem exists_isCentral_and_isJointNondegenerate {k V T : Type*} {d : ℕ} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    [AddCommGroup T] [Module k T] [Nontrivial T] (hd : 3 ≤ d) :
    ∃ Θ : (Fin d → V) →ₘₗ[k] T, IsCentral Θ hd ∧ IsJointNondegenerate Θ := by
  let bV := Module.finBasis k V; obtain ⟨t₀, ht₀⟩ := exists_ne (0 : T)
  let ψ : k →ₗ[k] T := LinearMap.toSpanSingleton k T t₀
  let Θ₀ : (Fin d → V) →ₘₗ[k] k :=
    (universalCentralForm k d (Module.finrank k V)).compLinearMap (fun _ ↦ bV.equivFun.toLinearMap)
  refine ⟨ψ.compMultilinearMap Θ₀, (isCentral_compMultilinearMap_of_injective ψ
      (smul_left_injective k ht₀) Θ₀ hd).mpr ((isCentral_compLinearMap_equiv bV.equivFun _ hd).mpr
      (isCentral_universalCentralForm hd Module.finrank_pos)),
    (isJointNondegenerate_compMultilinearMap_of_injective ψ (smul_left_injective k ht₀) Θ₀).mpr
      ((isJointNondegenerate_compLinearMap_equiv bV.equivFun _).mpr
        (isJointNondegenerate_universalCentralForm hd Module.finrank_pos))⟩

/-- Specialization of `exists_isCentral_and_isJointNondegenerate` to `d`-linear forms (`T = k`). -/
theorem exists_isCentral_and_isJointNondegenerate_form {k V : Type*} {d : ℕ} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V] (hd : 3 ≤ d) :
    ∃ Θ : (Fin d → V) →ₘₗ[k] k, IsCentral Θ hd ∧ IsJointNondegenerate Θ :=
  exists_isCentral_and_isJointNondegenerate hd

end UniversalCentralForm

/-! ### 4. Zariski openness, repaired Zariski density, and Errata 1b–1d disproofs -/

private theorem not_isCentral_of_subsingleton_domain {k V T : Type*} {d : ℕ} [Field k]
    [AddCommGroup V] [Module k V] [Subsingleton V] [AddCommGroup T] [Module k T]
    (Θ : (Fin d → V) →ₘₗ[k] T) (hd : 3 ≤ d) : ¬ IsCentral Θ hd := by
  rintro ⟨e⟩
  have h := congrArg e (Subtype.ext (by ext v; exact Subsingleton.elim _ _) : (0 : center Θ hd) = 1)
  change e 0 = e 1 at h
  have hz : e 0 = 0 := by have hcomm := AlgEquiv.commutes e (0 : k); simp at hcomm ⊢
  have ho : e 1 = 1 := by have hcomm := AlgEquiv.commutes e (1 : k); simp at hcomm ⊢
  exact zero_ne_one (hz.symm.trans (h.trans ho))

private theorem isOpen_zariski_setOf_isCentral_pi {k : Type*} {d n m : ℕ} [Field k]
    (hd : 3 ≤ d) (hn : 1 ≤ n) :
    @IsOpen ((Fin d → (Fin n → k)) →ₘₗ[k] (Fin m → k))
      (Module.zariskiTopology k ((Fin d → (Fin n → k)) →ₘₗ[k] (Fin m → k)))
      {Δ : (Fin d → (Fin n → k)) →ₘₗ[k] (Fin m → k) | IsCentral Δ hd} := by
  classical
  let W := (Fin d → (Fin n → k)) →ₘₗ[k] (Fin m → k)
  let _ : TopologicalSpace W := Module.zariskiTopology k W
  have _ : Nontrivial (Fin n → k) :=
    ⟨0, Pi.single ⟨0, hn⟩ 1, fun h ↦ one_ne_zero (congrFun h ⟨0, hn⟩).symm⟩
  let Coord := (Fin d → Fin n) × Fin m
  let e₂ : ((Fin d → Fin n) → (Fin m → k)) ≃ₗ[k] (Coord → k) :=
    { toFun := fun c q ↦ c q.1 q.2, invFun := fun g p l ↦ g (p, l)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let bW : Module.Basis Coord k W := Module.Basis.ofEquivFun
    ((Module.Basis.multilinearMapCoordEquiv k (fun _ : Fin d ↦ Pi.basisFun k (Fin n))).trans e₂)
  have hbW (Δ : W) (p : Fin d → Fin n) (l : Fin m) :
      bW.equivFun Δ (p, l) = Δ (fun t ↦ Pi.single (p t) 1) l := by
    have htuple : Module.Basis.multilinearTuple (fun _ : Fin d ↦ Pi.basisFun k (Fin n)) p =
        fun t ↦ Pi.single (p t) 1 := by
      ext t a; simp [Module.Basis.multilinearTuple_apply, Pi.basisFun_apply]
    change Δ (Module.Basis.multilinearTuple (fun _ : Fin d ↦ Pi.basisFun k (Fin n)) p) l = _
    rw [htuple]
  let o : Fin n := ⟨0, hn⟩; let S := {q : Fin n × Fin n // q ≠ (o, o)}
  let EqIdx := {rs : Fin d × Fin d // rs.1 ≠ rs.2} × (Fin d → Fin n) × Fin m × Fin n × Fin n
  let matOfVec : (S → k) →ₗ[k] Matrix (Fin n) (Fin n) k :=
    ∑ q : S, (LinearMap.proj q).smulRight (Matrix.single q.1.1 q.1.2 (1 : k))
  have hmatOfVec_apply (y : S → k) (i j : Fin n) :
      matOfVec y i j = if h : (i, j) = (o, o) then 0 else y ⟨(i, j), h⟩ := by
    simp only [matOfVec, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hzero {q : S} (hq : q.1 ≠ (i, j)) : Matrix.single q.1.1 q.1.2 (1 : k) i j = 0 := by
      rw [Matrix.single_apply]
      split_ifs with h1 <;> [exact absurd (Prod.ext h1.1 h1.2) hq; rfl]
    rcases Decidable.eq_or_ne (i, j) (o, o) with hij | hij
    · rw [dite_eq_left hij]
      exact Finset.sum_eq_zero fun q _ ↦ by rw [hzero (fun h ↦ q.2 (h.trans hij)), mul_zero]
    · rw [dite_eq_right hij, Finset.sum_eq_single ⟨(i, j), hij⟩
        (fun q _ hq ↦ by rw [hzero (fun h ↦ hq (Subtype.ext h)), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
  let Apoly (r s : Fin d) (p : Fin d → Fin n) (l : Fin m) :
      Matrix (Fin n) (Fin n) (MvPolynomial Coord k) :=
    Matrix.of fun u v ↦ MvPolynomial.X (Function.update (Function.update p r u) s v, l)
  let Epoly (q : S) : Matrix (Fin n) (Fin n) (MvPolynomial Coord k) := Matrix.single q.1.1 q.1.2 1
  let Bpoly : Matrix S EqIdx (MvPolynomial Coord k) := Matrix.of fun q idx ↦
    ((Epoly q).transpose * Apoly idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 -
      Apoly idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 * Epoly q) idx.2.2.2.1 idx.2.2.2.2
  let B (Δ : W) : Matrix S EqIdx k := Bpoly.map (MvPolynomial.eval (bW.equivFun Δ))
  have hB_entry (Δ : W) (q : S) (idx : EqIdx) :
      B Δ q idx = (((Matrix.single q.1.1 q.1.2 (1 : k)).transpose *
          coordSliceMatrix Δ idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 -
        coordSliceMatrix Δ idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 *
          Matrix.single q.1.1 q.1.2 (1 : k)) idx.2.2.2.1 idx.2.2.2.2) := by
    let ev := RingHom.mapMatrix (m := Fin n) (MvPolynomial.eval (bW.equivFun Δ))
    have hA : ev (Apoly idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1) =
        coordSliceMatrix Δ idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 := by
      ext u v; simp only [ev, RingHom.mapMatrix_apply, Apoly, Matrix.map_apply, Matrix.of_apply,
        MvPolynomial.eval_X, hbW, coordSliceMatrix_apply_piSingle]
    have hE (q' : S) : ev (Epoly q') = Matrix.single q'.1.1 q'.1.2 (1 : k) := by
      ext u v; simp only [ev, RingHom.mapMatrix_apply, Epoly, Matrix.map_apply, Matrix.single_apply]
      split_ifs <;> simp
    have htr : ev (Epoly q).transpose = (Matrix.single q.1.1 q.1.2 (1 : k)).transpose := by
      ext u v; simpa [ev, RingHom.mapMatrix_apply, Matrix.transpose_apply] using
        congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M v u) (hE q)
    have hmat : ev ((Epoly q).transpose * Apoly idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 -
          Apoly idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 * Epoly q) =
        (Matrix.single q.1.1 q.1.2 (1 : k)).transpose *
          coordSliceMatrix Δ idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 -
          coordSliceMatrix Δ idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 *
            Matrix.single q.1.1 q.1.2 (1 : k) := by rw [map_sub, map_mul, map_mul, htr, hA, hE q]
    simpa [B, Bpoly, ev, RingHom.mapMatrix_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M idx.2.2.2.1 idx.2.2.2.2) hmat
  have hsum_B (Δ : W) (y : S → k) (idx : EqIdx) :
      (∑ q : S, y q • (B Δ).row q) idx =
        (((matOfVec y).transpose * coordSliceMatrix Δ idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 -
          coordSliceMatrix Δ idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1 * matOfVec y)
            idx.2.2.2.1 idx.2.2.2.2) := by
    let A := coordSliceMatrix Δ idx.1.1.1 idx.1.1.2 idx.2.1 idx.2.2.1
    have hmat : (matOfVec y).transpose * A - A * matOfVec y = ∑ q : S, y q •
        ((Matrix.single q.1.1 q.1.2 (1 : k)).transpose * A -
          A * Matrix.single q.1.1 q.1.2 (1 : k)) := by
      rw [show matOfVec y = ∑ q : S, y q • Matrix.single q.1.1 q.1.2 (1 : k) by simp [matOfVec],
        Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, hB_entry]
    simpa [A, Matrix.sum_apply, Matrix.smul_apply] using
      (congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M idx.2.2.2.1 idx.2.2.2.2) hmat).symm
  have hli_iff (Δ : W) : LinearIndependent k (B Δ).row ↔ IsCentral Δ hd := by
    rw [Fintype.linearIndependent_iff, isCentral_iff_center_eq_bot Δ hd]
    refine ⟨fun hli ↦ eq_bot_iff.mpr fun φ hφ ↦ ?_, fun hbot y hy q ↦ ?_⟩
    · let X := LinearMap.toMatrix' φ; let Y := X - X o o • (1 : Matrix (Fin n) (Fin n) k)
      have hYmem : Matrix.toLin' Y ∈ centerSubmodule Δ := by
        simp only [Y, map_sub, map_smul, Matrix.toLin'_one]
        exact (centerSubmodule Δ).sub_mem (by simpa [X] using hφ)
          (smul_mem_centerSubmodule Δ (X o o) (one_mem_centerSubmodule Δ))
      have hmatY : matOfVec (fun q : S ↦ Y q.1.1 q.1.2) = Y := by
        ext i j; rw [hmatOfVec_apply]
        split_ifs with hij
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hij; simp [Y]
        · rfl
      have hy_zero : ∑ q : S, (fun q : S ↦ Y q.1.1 q.1.2) q • (B Δ).row q = 0 := by
        ext idx; rw [hsum_B, hmatY, Pi.zero_apply, Matrix.sub_apply, sub_eq_zero]
        exact congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M idx.2.2.2.1 idx.2.2.2.2)
          ((toLin'_mem_centerSubmodule_pi_iff Δ Y).mp hYmem
            idx.1.1.1 idx.1.1.2 idx.1.2 idx.2.1 idx.2.2.1)
      have hY0 : Y = 0 := by
        rw [← hmatY]; ext i j; rw [hmatOfVec_apply]; split_ifs with hij
        · rfl
        · exact hli _ hy_zero ⟨(i, j), hij⟩
      exact mem_bot_of_toMatrix'_eq_algebraMap (c := X o o)
        (by rw [Algebra.algebraMap_eq_smul_one]; exact sub_eq_zero.mp hY0)
    · have hmem : Matrix.toLin' (matOfVec y) ∈ center Δ hd := by
        rw [mem_center_iff_mem_centerSubmodule, toLin'_mem_centerSubmodule_pi_iff]
        intro r s hrs p l; ext i j
        have hidx := congrFun hy (⟨(r, s), hrs⟩, p, l, i, j)
        rw [hsum_B, Pi.zero_apply] at hidx; exact sub_eq_zero.mp hidx
      rw [hbot, Algebra.mem_bot, Set.mem_range] at hmem; obtain ⟨c, hc⟩ := hmem
      have hmat := congrArg LinearMap.toMatrix' hc
      rw [LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_algebraMap] at hmat
      have hoo := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M o o) hmat.symm
      rw [hmatOfVec_apply, dite_eq_left rfl] at hoo
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at hoo
      have hqq := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M q.1.1 q.1.2) hmat.symm
      rw [hmatOfVec_apply, dite_eq_right q.2] at hqq
      rcases eq_or_ne q.1.1 q.1.2 with heq | hne
      · have hdiag : (Matrix.scalar (Fin n) c) q.1.1 q.1.2 = c := by simp [Matrix.scalar_apply, heq]
        rw [hdiag, ← hoo] at hqq; exact hqq
      · simpa [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne] using hqq
  have hset : {Δ : W | IsCentral Δ hd} = ⋃ e : S ↪ EqIdx,
      {Δ : W | MvPolynomial.eval (bW.equivFun Δ) ((Bpoly.submatrix id e).det) ≠ 0} := by
    ext Δ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ← hli_iff Δ,
      Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
    exact exists_congr fun e ↦ by rw [RingHom.map_det]; rfl
  rw [hset]
  exact isOpen_iUnion fun e ↦ Module.isOpen_zariski_principal bW (Bpoly.submatrix id e).det

/-- **Unconditional Zariski openness of central `d`-linear maps**: over **every** field `k` and
for **every** pair of finite-dimensional `k`-vector spaces `V, T` and `3 ≤ d`, the subset
`{Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd}` is open in `Module.zariskiTopology`. -/
theorem isOpen_zariski_setOf_isCentral {k V T : Type*} {d : ℕ} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T] (hd : 3 ≤ d) :
    @IsOpen ((Fin d → V) →ₘₗ[k] T) (Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] T))
      {Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd} := by
  let _ : TopologicalSpace ((Fin d → V) →ₘₗ[k] T) :=
    Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] T)
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hempty : {Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd} = ∅ :=
      Set.eq_empty_of_forall_notMem fun Θ hΘ ↦ not_isCentral_of_subsingleton_domain Θ hd hΘ
    rw [hempty]; exact isOpen_empty
  · let n := Module.finrank k V; let m := Module.finrank k T
    have hn : 1 ≤ n := Module.finrank_pos
    let bV := Module.finBasis k V; let bT := Module.finBasis k T
    let L : ((Fin d → V) →ₘₗ[k] T) →ₗ[k] ((Fin d → (Fin n → k)) →ₘₗ[k] (Fin m → k)) :=
      { toFun := fun Θ ↦ bT.equivFun.toLinearMap.compMultilinearMap
          (Θ.compLinearMap fun _ ↦ bV.equivFun.symm.toLinearMap)
        map_add' := fun _ _ ↦ by ext v i; simp
        map_smul' := fun _ _ ↦ by ext v i; simp }
    have hpre : {Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd} =
        L ⁻¹' {Δ : (Fin d → (Fin n → k)) →ₘₗ[k] (Fin m → k) | IsCentral Δ hd} := by
      ext Θ
      exact ((isCentral_compMultilinearMap_of_injective bT.equivFun.toLinearMap
        bT.equivFun.injective _ hd).trans
          (isCentral_compLinearMap_equiv bV.equivFun.symm Θ hd)).symm
    let _ : TopologicalSpace ((Fin d → (Fin n → k)) →ₘₗ[k] (Fin m → k)) :=
      Module.zariskiTopology k ((Fin d → (Fin n → k)) →ₘₗ[k] (Fin m → k))
    rw [hpre]
    exact (isOpen_zariski_setOf_isCentral_pi hd hn).preimage (LinearMap.continuous_zariski L)

/-- **Unconditional Zariski openness of central `d`-linear forms**: over **every** field `k` and
for **every** finite-dimensional `k`-vector space `V` (`3 ≤ d`), the subset
`{Θ : (Fin d → V) →ₘₗ[k] k | IsCentral Θ hd}` is open in `Module.zariskiTopology`. -/
theorem isOpen_zariski_setOf_isCentral_form {k V : Type*} {d : ℕ} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (hd : 3 ≤ d) :
    @IsOpen ((Fin d → V) →ₘₗ[k] k) (Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] k))
      {Θ : (Fin d → V) →ₘₗ[k] k | IsCentral Θ hd} := isOpen_zariski_setOf_isCentral hd

/-- Over an infinite field `k`, for nontrivial finite-dimensional vector spaces `V` and `T` and
`3 ≤ d`, the set of central `d`-linear maps is dense in `Module.zariskiTopology`. -/
theorem dense_zariski_setOf_isCentral {k V T : Type*} {d : ℕ} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T] [Nontrivial T] (hd : 3 ≤ d) :
    @Dense ((Fin d → V) →ₘₗ[k] T) (Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] T))
      {Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd} := by
  obtain ⟨Θ, hΘ, _⟩ := exists_isCentral_and_isJointNondegenerate (k := k) (V := V) (T := T) hd
  exact Module.dense_of_isOpen_zariski (isOpen_zariski_setOf_isCentral hd) ⟨Θ, hΘ⟩

/-- Over an infinite field `k` and nontrivial finite-dimensional vector space `V` (`3 ≤ d`), the
set of central `d`-linear forms is dense in `Module.zariskiTopology`. -/
theorem dense_zariski_setOf_isCentral_form {k V : Type*} {d : ℕ} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V] (hd : 3 ≤ d) :
    @Dense ((Fin d → V) →ₘₗ[k] k) (Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] k))
      {Θ : (Fin d → V) →ₘₗ[k] k | IsCentral Θ hd} := dense_zariski_setOf_isCentral hd

/-- **Zariski openness and density of central `d`-linear maps**: over an infinite field `k`, for
nontrivial finite-dimensional `k`-vector spaces `V` and `T` and `3 ≤ d`, the locus of central
`d`-linear maps `{Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd}` is both open and dense in
`Module.zariskiTopology`. -/
theorem isOpen_and_dense_zariski_setOf_isCentral {k V T : Type*} {d : ℕ} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T] [Nontrivial T] (hd : 3 ≤ d) :
    @IsOpen ((Fin d → V) →ₘₗ[k] T) (Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] T))
        {Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd} ∧
      @Dense ((Fin d → V) →ₘₗ[k] T) (Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] T))
        {Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd} :=
  ⟨isOpen_zariski_setOf_isCentral hd, dense_zariski_setOf_isCentral hd⟩

/-- **Zariski openness and density of central `d`-linear forms**: over an infinite field `k` and
nontrivial finite-dimensional `k`-vector space `V` (`3 ≤ d`), the locus of central `d`-linear forms
`{Θ : (Fin d → V) →ₘₗ[k] k | IsCentral Θ hd}` is both open and dense in
`Module.zariskiTopology`. -/
theorem isOpen_and_dense_zariski_setOf_isCentral_form {k V : Type*} {d : ℕ} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V] (hd : 3 ≤ d) :
    @IsOpen ((Fin d → V) →ₘₗ[k] k) (Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] k))
        {Θ : (Fin d → V) →ₘₗ[k] k | IsCentral Θ hd} ∧
      @Dense ((Fin d → V) →ₘₗ[k] k) (Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] k))
        {Θ : (Fin d → V) →ₘₗ[k] k | IsCentral Θ hd} :=
  isOpen_and_dense_zariski_setOf_isCentral hd

/-- If `(V, T)` admits at least one jointly nondegenerate `d`-linear map `Θ₀` on a nontrivial
finite-dimensional space `V`, then `T` is automatically nontrivial, so the set of central `d`-linear
maps `{Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd}` is Zariski open and dense over any infinite
field `k` (`3 ≤ d`). -/
theorem IsJointNondegenerate.isOpen_and_dense_zariski_setOf_isCentral {k V T : Type*} {d : ℕ}
    [Field k] [Infinite k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    {Θ₀ : (Fin d → V) →ₘₗ[k] T} (hnd : IsJointNondegenerate Θ₀) (hd : 3 ≤ d) :
    @IsOpen ((Fin d → V) →ₘₗ[k] T) (Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] T))
        {Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd} ∧
      @Dense ((Fin d → V) →ₘₗ[k] T) (Module.zariskiTopology k ((Fin d → V) →ₘₗ[k] T))
        {Θ : (Fin d → V) →ₘₗ[k] T | IsCentral Θ hd} := by
  have _ : Nontrivial T := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    exact hu (isJointNondegenerate_iff.mp hnd u fun _ _ ↦ Subsingleton.elim _ _)
  exact Papers.arxiv_2110_07915.isOpen_and_dense_zariski_setOf_isCentral hd

/-! ### 5. Compiling disproofs for Errata 1b–1d -/

private theorem not_zero_isCentral_fin_two {k T : Type*} {d : ℕ} [Field k]
    [AddCommGroup T] [Module k T] (hd : 3 ≤ d) :
    ¬ IsCentral (0 : (Fin d → (Fin 2 → k)) →ₘₗ[k] T) hd := by
  intro hcent; rw [isCentral_iff_center_eq_bot _ hd] at hcent
  have hmem : Matrix.toLin' (Matrix.single 0 0 (1 : k)) ∈
      center (0 : (Fin d → (Fin 2 → k)) →ₘₗ[k] T) hd := by simp
  rw [hcent, Algebra.mem_bot, Set.mem_range] at hmem; obtain ⟨c, hc⟩ := hmem
  have hmat := congrArg LinearMap.toMatrix' hc
  rw [LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_algebraMap] at hmat
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) hmat
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 1) hmat
  simp only [Matrix.single_apply, and_self, ↓reduceIte, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] at h00 h11
  rw [ite_eq_right (fun h ↦ absurd h (by decide : (1 : Fin 2) ≠ 0).symm)] at h11
  exact one_ne_zero (h00.symm.trans h11)

/-- **Erratum 1b disproof**: over `k = ℂ` with `V = Fin 0 → ℂ`, `T = ℂ`, and `d = 3`, the locus of
central `3`-linear forms is empty and therefore **not** Zariski dense. -/
theorem not_dense_zariski_setOf_isCentral_subsingleton_domain :
    ¬ @Dense ((Fin 3 → (Fin 0 → ℂ)) →ₘₗ[ℂ] ℂ)
      (Module.zariskiTopology ℂ ((Fin 3 → (Fin 0 → ℂ)) →ₘₗ[ℂ] ℂ))
      {Θ : (Fin 3 → (Fin 0 → ℂ)) →ₘₗ[ℂ] ℂ | IsCentral Θ (by decide)} := by
  let _ : TopologicalSpace ((Fin 3 → (Fin 0 → ℂ)) →ₘₗ[ℂ] ℂ) := Module.zariskiTopology ℂ _
  intro hdense; obtain ⟨Θ, hΘ⟩ := hdense.nonempty
  exact not_isCentral_of_subsingleton_domain Θ (by decide) hΘ

/-- **Erratum 1c disproof**: over `k = ℂ` with `V = Fin 2 → ℂ`, `T = Fin 0 → ℂ`, and `d = 3`, the
locus of central `3`-linear maps is empty and therefore **not** Zariski dense. -/
theorem not_dense_zariski_setOf_isCentral_subsingleton_codomain :
    ¬ @Dense ((Fin 3 → (Fin 2 → ℂ)) →ₘₗ[ℂ] (Fin 0 → ℂ))
      (Module.zariskiTopology ℂ ((Fin 3 → (Fin 2 → ℂ)) →ₘₗ[ℂ] (Fin 0 → ℂ)))
      {Θ : (Fin 3 → (Fin 2 → ℂ)) →ₘₗ[ℂ] (Fin 0 → ℂ) | IsCentral Θ (by decide)} := by
  let _ : TopologicalSpace ((Fin 3 → (Fin 2 → ℂ)) →ₘₗ[ℂ] (Fin 0 → ℂ)) :=
    Module.zariskiTopology ℂ _
  intro hdense; obtain ⟨Θ, hΘ⟩ := hdense.nonempty
  have hΘ0 : Θ = 0 := by ext v i; exact Fin.elim0 i
  rw [hΘ0] at hΘ; exact not_zero_isCentral_fin_two (by decide) hΘ

/-- **Erratum 1d disproof**: over the finite prime field `ZMod 5` (characteristic `5 > 3`) with
`V = Fin 2 → ZMod 5`, `T = ZMod 5`, and `d = 3`, the locus of central `3`-linear forms is **not**
Zariski dense in `Module.zariskiTopology`. -/
theorem not_dense_zariski_setOf_isCentral_zmod5 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ¬ @Dense ((Fin 3 → (Fin 2 → ZMod 5)) →ₘₗ[ZMod 5] ZMod 5)
      (Module.zariskiTopology (ZMod 5) ((Fin 3 → (Fin 2 → ZMod 5)) →ₘₗ[ZMod 5] ZMod 5))
      {Θ : (Fin 3 → (Fin 2 → ZMod 5)) →ₘₗ[ZMod 5] ZMod 5 | IsCentral Θ (by decide)} := by
  intro _
  let W := (Fin 3 → (Fin 2 → ZMod 5)) →ₘₗ[ZMod 5] ZMod 5
  let _ : TopologicalSpace W := Module.zariskiTopology (ZMod 5) W
  let _ : TopologicalSpace (Fin (Module.finrank (ZMod 5) W) → ZMod 5) :=
    AlgebraicGeometry.affineZariskiTopology (ZMod 5) (Fin (Module.finrank (ZMod 5) W))
  have _ : T1Space (Fin (Module.finrank (ZMod 5) W) → ZMod 5) :=
    AlgebraicGeometry.t1Space_affineZariski
  have _ : T1Space W :=
    (Module.zariskiHomeomorph (Module.finBasis (ZMod 5) W).equivFun).symm.t1Space
  have _ : Finite W := Finite.of_equiv _ (Module.Basis.multilinearMapCoordEquiv (ZMod 5)
    (fun _ : Fin 3 ↦ Pi.basisFun (ZMod 5) (Fin 2))).symm.toEquiv
  have hclosed : IsClosed ({Θ : W | IsCentral Θ (by decide)} : Set W) := (Set.toFinite _).isClosed
  intro hdense
  exact not_zero_isCentral_fin_two (by decide)
    ((hclosed.closure_eq ▸ hdense.closure_eq) ▸ Set.mem_univ (0 : W) :
      (0 : W) ∈ {Θ : W | IsCentral Θ (by decide)})

end Papers.arxiv_2110_07915
