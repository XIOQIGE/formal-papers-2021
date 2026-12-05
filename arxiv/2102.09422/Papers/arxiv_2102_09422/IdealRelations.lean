module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09422.Defs
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Generating Relations for $\mathcal{E}^{S^2}_V$, Cycle Vanishing, and Homogeneous Generators

Polarization identities and basis generating sets for $\mathcal{E}^{S^2}_V(n + 1)$, a counterexample
over $\mathbb{Q}^2$ to strict inequality indexing in the three-term generator family, triangle sum
relations in $\Lambda^{S^2}_V(n + 1)$, vanishing of generators with monochromatic cycles or
inhomogeneous components, generation of $\Lambda^{S^2}_V(2d + 1)$ by homogeneous cycle-free
partitions, repeated-entry vanishing, and vanishing above $2 \dim V$, under standard Lean axioms.

Anchored to `main.tex` (`arXiv:2102.09422v1`): Remark 1.3 (`main.tex:212-215`), Lemma 1.6
(`lemma2`, `main.tex:250-257`), Lemma 1.7 (`relemma1`, `main.tex:259-290`), Remark 1.8 (`remba`,
`main.tex:294-381`), Remarks 3.3–3.4 (`fig4`, `3triangles`, `main.tex:1028-1166`), and Lemma 3.5
(`generators`, `main.tex:1177-1281`).
-/

public section

namespace Papers.arxiv_2102_09422

open SimpleGraph Finset
open scoped TensorProduct

private lemma ringChar_ne_one (K : Type*) [Field K] : ringChar K ≠ 1 := fun h1 ↦
  one_ne_zero (α := K) (by simpa using (ringChar.spec K 1).mpr ⟨1, by omega⟩)
theorem isUnit_two_of_ringChar_ne {K : Type*} [Field K] (h2 : ringChar K ≠ 2) : IsUnit (2 : K) := by
  rw [isUnit_iff_ne_zero]; intro h0
  have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp (by exact_mod_cast h0)
  have hc0 : ringChar K = 0 := by
    have := Nat.le_of_dvd (by decide) hdvd; have := ringChar_ne_one K; omega
  rcases hdvd with ⟨m, hm⟩; rw [hc0, zero_mul] at hm; omega
theorem isUnit_three_of_ringChar_ne {K : Type*} [Field K] (h3 : ringChar K ≠ 3) :
    IsUnit (3 : K) := by
  rw [isUnit_iff_ne_zero]; intro h0
  have hdvd : ringChar K ∣ 3 := (ringChar.spec K 3).mp (by exact_mod_cast h0)
  have h02 : ringChar K = 0 ∨ ringChar K = 2 := by
    have := Nat.le_of_dvd (by decide) hdvd; have := ringChar_ne_one K; omega
  rcases h02 with hc | hc <;> (rcases hdvd with ⟨m, hm⟩; rw [hc] at hm; omega)
private lemma sym2LT_xy_ne_xz {n : ℕ} {x y z : Fin n} (h : x < y) (h' : y < z) :
    (⟨(x, y), h⟩ : sym2LT n) ≠ ⟨(x, z), h.trans h'⟩ := fun e ↦ h'.ne (congrArg (·.1.2) e)
private lemma sym2LT_xy_ne_yz {n : ℕ} {x y z : Fin n} (h : x < y) (h' : y < z) :
    (⟨(x, y), h⟩ : sym2LT n) ≠ ⟨(y, z), h'⟩ := fun e ↦ h.ne (congrArg (·.1.1) e)
private lemma sym2LT_xz_ne_yz {n : ℕ} {x y z : Fin n} (h : x < y) (h' : y < z) :
    (⟨(x, z), h.trans h'⟩ : sym2LT n) ≠ ⟨(y, z), h'⟩ := fun e ↦ h.ne (congrArg (·.1.1) e)
/-- Splice `(u, v, w)` into `f : sym2LT n → V` at `(x, y)`, `(x, z)`, and `(y, z)`. -/
def triangleUpdate {V : Type*} {n : ℕ} (f : sym2LT n → V) {x y z : Fin n}
    (hxy : x < y) (hyz : y < z) (u v w : V) : sym2LT n → V :=
  Function.update (Function.update (Function.update f ⟨(x, y), hxy⟩ u) ⟨(x, z), hxy.trans hyz⟩ v)
    ⟨(y, z), hyz⟩ w
section UpdateAPI
variable {V : Type*} {n : ℕ} (f : sym2LT n → V) {x y z : Fin n} (hxy : x < y) (hyz : y < z)
theorem triangleUpdate_def (u v w : V) : triangleUpdate f hxy hyz u v w = Function.update
    (Function.update (Function.update f ⟨(x, y), hxy⟩ u) ⟨(x, z), hxy.trans hyz⟩ v)
    ⟨(y, z), hyz⟩ w := by rfl
@[simp] theorem triangleUpdate_xy (u v w : V) : triangleUpdate f hxy hyz u v w ⟨(x, y), hxy⟩ = u :=
  by simp [triangleUpdate, sym2LT_xy_ne_yz hxy hyz, sym2LT_xy_ne_xz hxy hyz]
@[simp] theorem triangleUpdate_xz (u v w : V) :
    triangleUpdate f hxy hyz u v w ⟨(x, z), hxy.trans hyz⟩ = v := by
  simp [triangleUpdate, sym2LT_xz_ne_yz hxy hyz]
@[simp] theorem triangleUpdate_yz (u v w : V) : triangleUpdate f hxy hyz u v w ⟨(y, z), hyz⟩ = w :=
  by simp [triangleUpdate]
theorem triangleUpdate_of_ne (u v w : V) {p : sym2LT n} (h₁ : p ≠ ⟨(x, y), hxy⟩)
    (h₂ : p ≠ ⟨(x, z), hxy.trans hyz⟩) (h₃ : p ≠ ⟨(y, z), hyz⟩) :
    triangleUpdate f hxy hyz u v w p = f p := by simp [triangleUpdate, h₁, h₂, h₃]
@[simp] theorem triangleUpdate_self :
    triangleUpdate f hxy hyz (f ⟨(x, y), hxy⟩) (f ⟨(x, z), hxy.trans hyz⟩) (f ⟨(y, z), hyz⟩) =
      f := by ext p; simp only [triangleUpdate_def, Function.update_apply]; split_ifs <;> simp_all
private lemma triangleUpdate_comm_xy (u v w : V) : triangleUpdate f hxy hyz u v w = Function.update
    (Function.update (Function.update f ⟨(x, z), hxy.trans hyz⟩ v) ⟨(y, z), hyz⟩ w)
    ⟨(x, y), hxy⟩ u := by
  rw [triangleUpdate_def, Function.update_comm (sym2LT_xy_ne_xz hxy hyz),
    Function.update_comm (sym2LT_xy_ne_yz hxy hyz)]
private lemma triangleUpdate_comm_xz (u v w : V) : triangleUpdate f hxy hyz u v w = Function.update
    (Function.update (Function.update f ⟨(x, y), hxy⟩ u) ⟨(y, z), hyz⟩ w)
    ⟨(x, z), hxy.trans hyz⟩ v := by
  rw [triangleUpdate_def, Function.update_comm (sym2LT_xz_ne_yz hxy hyz)]
end UpdateAPI
theorem comp_triangleUpdate {V W : Type*} {n : ℕ} (g : V → W) (f : sym2LT n → V)
    {x y z : Fin n} (hxy : x < y) (hyz : y < z) (u v w : V) :
    g ∘ triangleUpdate f hxy hyz u v w = triangleUpdate (g ∘ f) hxy hyz (g u) (g v) (g w) := by
  ext p; simp only [Function.comp_apply, triangleUpdate_def, Function.update_apply]
  split_ifs <;> rfl
/-- Simple tensor in `TensorS2 k V n` obtained by splicing `(u, v, w)` into `f` on `(x, y, z)`. -/
def triangleTprod {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] {n : ℕ}
    (f : sym2LT n → V) {x y z : Fin n} (hxy : x < y) (hyz : y < z) (u v w : V) : TensorS2 k V n :=
  ⨂ₜ[k] p : sym2LT n, triangleUpdate f hxy hyz u v w p
section SemiringLinearity
variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] {n : ℕ}
  (f : sym2LT n → V) {x y z : Fin n} (hxy : x < y) (hyz : y < z)
theorem triangleTprod_def (u v w : V) : triangleTprod (k := k) f hxy hyz u v w =
    ⨂ₜ[k] p : sym2LT n, triangleUpdate f hxy hyz u v w p := by rfl
@[simp] theorem triangleTprod_add_fst (u₁ u₂ v w : V) :
    triangleTprod (k := k) f hxy hyz (u₁ + u₂) v w =
      triangleTprod (k := k) f hxy hyz u₁ v w + triangleTprod (k := k) f hxy hyz u₂ v w := by
  simp only [triangleTprod_def, triangleUpdate_comm_xy]; apply MultilinearMap.map_update_add
@[simp] theorem triangleTprod_add_snd (u v₁ v₂ w : V) :
    triangleTprod (k := k) f hxy hyz u (v₁ + v₂) w =
      triangleTprod (k := k) f hxy hyz u v₁ w + triangleTprod (k := k) f hxy hyz u v₂ w := by
  simp only [triangleTprod_def, triangleUpdate_comm_xz]; apply MultilinearMap.map_update_add
@[simp] theorem triangleTprod_add_thd (u v w₁ w₂ : V) :
    triangleTprod (k := k) f hxy hyz u v (w₁ + w₂) =
      triangleTprod (k := k) f hxy hyz u v w₁ + triangleTprod (k := k) f hxy hyz u v w₂ := by
  simp only [triangleTprod_def, triangleUpdate_def]; apply MultilinearMap.map_update_add
@[simp] theorem triangleTprod_smul_fst (r : k) (u v w : V) :
    triangleTprod (k := k) f hxy hyz (r • u) v w = r • triangleTprod (k := k) f hxy hyz u v w := by
  simp only [triangleTprod_def, triangleUpdate_comm_xy]; apply MultilinearMap.map_update_smul
@[simp] theorem triangleTprod_smul_snd (r : k) (u v w : V) :
    triangleTprod (k := k) f hxy hyz u (r • v) w = r • triangleTprod (k := k) f hxy hyz u v w := by
  simp only [triangleTprod_def, triangleUpdate_comm_xz]; apply MultilinearMap.map_update_smul
@[simp] theorem triangleTprod_smul_thd (r : k) (u v w : V) :
    triangleTprod (k := k) f hxy hyz u v (r • w) = r • triangleTprod (k := k) f hxy hyz u v w := by
  simp only [triangleTprod_def, triangleUpdate_def]; apply MultilinearMap.map_update_smul
end SemiringLinearity
theorem triangleTprod_same_mem_idealS2 {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} (f : sym2LT n → V) {x y z : Fin n} (hxy : x < y) (hyz : y < z) (u : V) :
    triangleTprod (k := k) f hxy hyz u u u ∈ IdealS2 k V n :=
  tprod_mem_idealS2 hxy hyz (by simp) (by simp)

section PolarizationAndGenerators
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
theorem equ2_mem_idealS2 {n : ℕ} (f : sym2LT n → V) {x y z : Fin n} (hxy : x < y) (hyz : y < z)
    (u v w : V) :
    triangleTprod (k := k) f hxy hyz u v w + triangleTprod (k := k) f hxy hyz u w v +
      triangleTprod (k := k) f hxy hyz v u w + triangleTprod (k := k) f hxy hyz w u v +
      triangleTprod (k := k) f hxy hyz v w u + triangleTprod (k := k) f hxy hyz w v u ∈
      IdealS2 k V n := by
  let T := triangleTprod (k := k) f hxy hyz
  have hpol : T u v w + T u w v + T v u w + T w u v + T v w u + T w v u =
      T (u + v + w) (u + v + w) (u + v + w) - T (u + v) (u + v) (u + v) -
        T (u + w) (u + w) (u + w) - T (v + w) (v + w) (v + w) + T u u u + T v v v + T w w w := by
    simp only [T, triangleTprod_add_fst, triangleTprod_add_snd, triangleTprod_add_thd]; abel
  change T u v w + T u w v + T v u w + T w u v + T v w u + T w v u ∈ IdealS2 k V n; rw [hpol]
  refine add_mem (add_mem (add_mem (sub_mem (sub_mem (sub_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;>
    exact triangleTprod_same_mem_idealS2 f hxy hyz _
theorem two_smul_equ1_mem_idealS2 {n : ℕ} (f : sym2LT n → V) {x y z : Fin n} (hxy : x < y)
    (hyz : y < z) (u v : V) : 2 • (triangleTprod (k := k) f hxy hyz u u v +
      triangleTprod (k := k) f hxy hyz u v u + triangleTprod (k := k) f hxy hyz v u u) ∈
      IdealS2 k V n := by
  let T := triangleTprod (k := k) f hxy hyz
  change 2 • (T u u v + T u v u + T v u u) ∈ IdealS2 k V n
  rw [show 2 • (T u u v + T u v u + T v u u) =
    T u v u + T u u v + T v u u + T u u v + T v u u + T u v u by rw [two_smul]; abel]
  exact equ2_mem_idealS2 (k := k) f hxy hyz u v u
theorem equ1_mem_idealS2 {n : ℕ} (h2 : IsUnit (2 : k)) (f : sym2LT n → V) {x y z : Fin n}
    (hxy : x < y) (hyz : y < z) (u v : V) : triangleTprod (k := k) f hxy hyz u u v +
      triangleTprod (k := k) f hxy hyz u v u + triangleTprod (k := k) f hxy hyz v u u ∈
      IdealS2 k V n := by
  let S := triangleTprod (k := k) f hxy hyz u u v + triangleTprod (k := k) f hxy hyz u v u +
    triangleTprod (k := k) f hxy hyz v u u
  have hmem : (2 : k) • S ∈ IdealS2 k V n := by
    rw [show (2 : k) • S = (2 : ℕ) • S by rw [← Nat.cast_smul_eq_nsmul k 2 S, Nat.cast_ofNat]]
    exact two_smul_equ1_mem_idealS2 (k := k) f hxy hyz u v
  simpa [smul_smul] using Submodule.smul_mem (IdealS2 k V n) (↑h2.unit⁻¹ : k) hmem
/-- Six-term triangle-symmetrized basis elements in `TensorS2 k V n` indexed by `i ≤ j ≤ l`. -/
def symmetrizedGenSet {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ) : Set (TensorS2 k V n) :=
  { t | ∃ (f : sym2LT n → Fin d) (x y z : Fin n) (hxy : x < y) (hyz : y < z) (i j l : Fin d),
    i ≤ j ∧ j ≤ l ∧ t = triangleTprod (k := k) (b ∘ f) hxy hyz (b i) (b j) (b l) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b i) (b l) (b j) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b j) (b i) (b l) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b l) (b i) (b j) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b j) (b l) (b i) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b l) (b j) (b i) }
/-- Upper-triangular $3 \times 3$ simple tensor specified by its three vector entries. -/
def fin3SimpleTensorMatrix {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (u01 u02 u12 : M) : TensorS2 R M 3 :=
  simpleTensorMatrix fun i j _ ↦ match i.val, j.val with | 0, 1 => u01 | 0, 2 => u02 | _, _ => u12
theorem fin3SimpleTensorMatrix_def {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (u01 u02 u12 : M) : fin3SimpleTensorMatrix (R := R) u01 u02 u12 = simpleTensorMatrix
      fun i j _ ↦ match i.val, j.val with | 0, 1 => u01 | 0, 2 => u02 | _, _ => u12 := by rfl
private lemma triangleTprod_fin3_eq_fin3SimpleTensorMatrix (f : sym2LT 3 → V) {x y z : Fin 3}
    (hxy : x < y) (hyz : y < z) (u01 u02 u12 : V) :
    triangleTprod (k := k) f hxy hyz u01 u02 u12 = fin3SimpleTensorMatrix (R := k) u01 u02 u12 := by
  obtain ⟨rfl, rfl, rfl⟩ : x = 0 ∧ y = 1 ∧ z = 2 := by omega
  rw [triangleTprod_def, fin3SimpleTensorMatrix_def, simpleTensorMatrix_def]; congr 1
  ext ⟨⟨a, c⟩, hac⟩; fin_cases a <;> fin_cases c <;> first | exact absurd hac (by decide) | simp
/-- Six-term symmetrized $3 \times 3$ basis generators in `TensorS2 k V 3` for `i ≤ j ≤ l`. -/
def symmetrizedGenSetFin3 {d : ℕ} (b : Module.Basis (Fin d) k V) : Set (TensorS2 k V 3) :=
  { t | ∃ i j l : Fin d, i ≤ j ∧ j ≤ l ∧ t =
    fin3SimpleTensorMatrix (R := k) (b i) (b j) (b l) +
      fin3SimpleTensorMatrix (R := k) (b i) (b l) (b j) +
    fin3SimpleTensorMatrix (R := k) (b j) (b i) (b l) +
      fin3SimpleTensorMatrix (R := k) (b l) (b i) (b j) +
    fin3SimpleTensorMatrix (R := k) (b j) (b l) (b i) +
      fin3SimpleTensorMatrix (R := k) (b l) (b j) (b i) }
theorem IdealS2_eq_span_symmetrized {d : ℕ} (h2 : IsUnit (2 : k)) (h3 : IsUnit (3 : k))
    (b : Module.Basis (Fin d) k V) (n : ℕ) :
    IdealS2 k V n = Submodule.span k (symmetrizedGenSet b n) := by
  refine le_antisymm ?_ ?_
  · rw [IdealS2_def, Submodule.span_le]; rintro _ ⟨M, rfl, x, y, z, hxy, hyz, h₁, h₂⟩
    let p₁ : sym2LT n := ⟨(x, y), hxy⟩; let p₂ : sym2LT n := ⟨(x, z), hxy.trans hyz⟩
    let p₃ : sym2LT n := ⟨(y, z), hyz⟩; have hp₁₂ : p₁ ≠ p₂ := sym2LT_xy_ne_xz hxy hyz
    have hp₁₃ : p₁ ≠ p₃ := sym2LT_xy_ne_yz hxy hyz; have hp₂₃ : p₂ ≠ p₃ := sym2LT_xz_ne_yz hxy hyz
    let g : sym2LT n → V := fun p ↦ M p.1.1 p.1.2 p.2; let t : TensorS2 k V n := ⨂ₜ[k] p, g p
    let B := Basis.piTensorProduct (fun _ : sym2LT n ↦ b)
    let T (f : sym2LT n → Fin d) := triangleTprod (k := k) (b ∘ f) hxy hyz
    have hact (π : Equiv.Perm (sym2LT n)) (hπ : ∀ p, p ≠ p₁ → p ≠ p₂ → p ≠ p₃ → π p = p) :
        t = ∑ f : sym2LT n → Fin d,
          B.repr t f • T f (b (f (π p₁))) (b (f (π p₂))) (b (f (π p₃))) := by
      let R := PiTensorProduct.reindex k (fun _ : sym2LT n ↦ V) π.symm
      have hg (p : sym2LT n) : g (π p) = g p := by
        by_cases h : p = p₁ ∨ p = p₂ ∨ p = p₃
        · have hπ_in : π p = p₁ ∨ π p = p₂ ∨ π p = p₃ := by
            by_contra hout; push Not at hout
            have heq : π p = p := π.injective (hπ (π p) hout.1 hout.2.1 hout.2.2)
            rcases h with rfl | rfl | rfl; exacts [hout.1 heq, hout.2.1 heq, hout.2.2 heq]
          rcases h with rfl | rfl | rfl <;> rcases hπ_in with hp' | hp' | hp' <;>
            simp only [hp', g, p₁, p₂, p₃, h₁, h₂]
        · push Not at h; rw [hπ p h.1 h.2.1 h.2.2]
      have hRt : R t = t := by simp only [R, t, PiTensorProduct.reindex_tprod, Equiv.symm_symm, hg]
      have hRB (f : sym2LT n → Fin d) :
          R (B f) = T f (b (f (π p₁))) (b (f (π p₂))) (b (f (π p₃))) := by
        simp only [R, B, T, Basis.piTensorProduct_apply, PiTensorProduct.reindex_tprod,
          Equiv.symm_symm, triangleTprod_def]
        congr 1; ext p; simp only [triangleUpdate_def, Function.update_apply, Function.comp_apply]
        split_ifs with h₃' h₂' h₁'
        exacts [congrArg (b ∘ f) (congrArg π h₃'), congrArg (b ∘ f) (congrArg π h₂'),
          congrArg (b ∘ f) (congrArg π h₁'), congrArg (b ∘ f) (hπ p h₁' h₂' h₃')]
      classical conv_lhs => rw [← hRt, ← B.sum_repr t, map_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by rw [map_smul, hRB]
    classical
    let S (f : sym2LT n → Fin d) (a c e : Fin d) :=
      T f (b a) (b c) (b e) + T f (b a) (b e) (b c) + T f (b c) (b a) (b e) +
        T f (b e) (b a) (b c) + T f (b c) (b e) (b a) + T f (b e) (b c) (b a)
    have h6t : (6 : k) • t = ∑ f : sym2LT n → Fin d, B.repr t f • S f (f p₁) (f p₂) (f p₃) := by
      have e1 := hact 1 fun _ _ _ _ ↦ rfl
      have e2 := hact (Equiv.swap p₂ p₃) fun _ _ h₂' h₃' ↦ Equiv.swap_apply_of_ne_of_ne h₂' h₃'
      have e3 := hact (Equiv.swap p₁ p₂) fun _ h₁' h₂' _ ↦ Equiv.swap_apply_of_ne_of_ne h₁' h₂'
      have e4 := hact ((Equiv.swap p₁ p₂).trans (Equiv.swap p₂ p₃)) fun p h₁' h₂' h₃' ↦ by
        simp [Equiv.swap_apply_of_ne_of_ne, h₁', h₂', h₃']
      have e5 := hact ((Equiv.swap p₂ p₃).trans (Equiv.swap p₁ p₂)) fun p h₁' h₂' h₃' ↦ by
        simp [Equiv.swap_apply_of_ne_of_ne, h₁', h₂', h₃']
      have e6 := hact (Equiv.swap p₁ p₃) fun _ h₁' _ h₃' ↦ Equiv.swap_apply_of_ne_of_ne h₁' h₃'
      simp only [Equiv.Perm.coe_one, id_eq, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp₁₂ hp₁₃,
        Equiv.swap_apply_of_ne_of_ne hp₁₃.symm hp₂₃.symm,
        Equiv.swap_apply_of_ne_of_ne hp₁₂.symm hp₂₃] at e1 e2 e3 e4 e5 e6
      rw [show (6 : k) = 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
      simp only [S, add_smul, one_smul, smul_add, Finset.sum_add_distrib]
      rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]
    have hS (f : sym2LT n → Fin d) :
        S f (f p₁) (f p₂) (f p₃) ∈ Submodule.span k (symmetrizedGenSet b n) := by
      have hm {a c e : Fin d} (hac : a ≤ c) (hce : c ≤ e)
          (heq : S f (f p₁) (f p₂) (f p₃) = S f a c e) :
          S f (f p₁) (f p₂) (f p₃) ∈ Submodule.span k (symmetrizedGenSet b n) :=
        heq ▸ Submodule.subset_span ⟨f, x, y, z, hxy, hyz, a, c, e, hac, hce, rfl⟩
      rcases le_total (f p₁) (f p₂) with u1 | u1 <;> rcases le_total (f p₂) (f p₃) with u2 | u2 <;>
        rcases le_total (f p₁) (f p₃) with u3 | u3
      exacts [hm u1 u2 rfl, hm u3 u1 (by dsimp only [S]; abel), hm u3 u2 (by dsimp only [S]; abel),
        hm u3 u1 (by dsimp only [S]; abel), hm u1 u3 (by dsimp only [S]; abel),
        hm u2 u3 (by dsimp only [S]; abel), hm u3 u2 (by dsimp only [S]; abel),
        hm u2 u1 (by dsimp only [S]; abel)]
    have h6mem : (6 : k) • t ∈ Submodule.span k (symmetrizedGenSet b n) :=
      h6t ▸ Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _ (hS f)
    have h6u : IsUnit (6 : k) := (show (6 : k) = 2 * 3 by norm_num) ▸ h2.mul h3
    simpa [t, g, simpleTensorMatrix_def, smul_smul] using Submodule.smul_mem _ (↑h6u.unit⁻¹) h6mem
  · rw [Submodule.span_le]; rintro _ ⟨f, x, y, z, hxy, hyz, i, j, l, -, -, rfl⟩
    exact equ2_mem_idealS2 (b ∘ f) hxy hyz (b i) (b j) (b l)
theorem IdealS2_three_eq_span_symmetrized {d : ℕ} (h2 : IsUnit (2 : k)) (h3 : IsUnit (3 : k))
    (b : Module.Basis (Fin d) k V) :
    IdealS2 k V 3 = Submodule.span k (symmetrizedGenSetFin3 b) := by
  rw [IdealS2_eq_span_symmetrized h2 h3 b 3]; rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show symmetrizedGenSet b 3 = ∅ by ext; simp [symmetrizedGenSet],
      show symmetrizedGenSetFin3 b = ∅ by ext; simp [symmetrizedGenSetFin3]]
  · congr 1; ext t; constructor
    · rintro ⟨f, x, y, z, hxy, hyz, i, j, l, hij, hjl, rfl⟩
      exact ⟨i, j, l, hij, hjl, by simp only [triangleTprod_fin3_eq_fin3SimpleTensorMatrix]⟩
    · rintro ⟨i, j, l, hij, hjl, rfl⟩
      exact ⟨fun _ ↦ ⟨0, hd⟩, 0, 1, 2, by decide, by decide, i, j, l, hij, hjl,
        by simp only [triangleTprod_fin3_eq_fin3SimpleTensorMatrix]⟩
/-- Monochromatic-triangle basis generators `(b i, b i, b i)` of `IdealS2 k V n`. -/
def rembaSet0 {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ) : Set (TensorS2 k V n) :=
  { t | ∃ (f : sym2LT n → Fin d) (x y z : Fin n) (hxy : x < y) (hyz : y < z) (i : Fin d),
    t = triangleTprod (k := k) (b ∘ f) hxy hyz (b i) (b i) (b i) }
/-- Three-term two-color basis generators indexed by distinct `i ≠ j` in `Fin d`. -/
def rembaSet1Ne {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ) : Set (TensorS2 k V n) :=
  { t | ∃ (f : sym2LT n → Fin d) (x y z : Fin n) (hxy : x < y) (hyz : y < z) (i j : Fin d),
    i ≠ j ∧ t = triangleTprod (k := k) (b ∘ f) hxy hyz (b i) (b i) (b j) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b i) (b j) (b i) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b j) (b i) (b i) }
/-- Three-term two-color basis generators restricted to strict inequality `i < j` in `Fin d`. -/
def rembaSet1StrictLT {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ) : Set (TensorS2 k V n) :=
  { t | ∃ (f : sym2LT n → Fin d) (x y z : Fin n) (hxy : x < y) (hyz : y < z) (i j : Fin d),
    i < j ∧ t = triangleTprod (k := k) (b ∘ f) hxy hyz (b i) (b i) (b j) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b i) (b j) (b i) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b j) (b i) (b i) }
/-- Six-term three-color basis generators of `IdealS2 k V n` indexed by `i < j < l` in `Fin d`. -/
def rembaSet2 {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ) : Set (TensorS2 k V n) :=
  { t | ∃ (f : sym2LT n → Fin d) (x y z : Fin n) (hxy : x < y) (hyz : y < z) (i j l : Fin d),
    i < j ∧ j < l ∧ t = triangleTprod (k := k) (b ∘ f) hxy hyz (b i) (b j) (b l) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b i) (b l) (b j) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b j) (b i) (b l) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b l) (b i) (b j) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b j) (b l) (b i) +
      triangleTprod (k := k) (b ∘ f) hxy hyz (b l) (b j) (b i) }
theorem IdealS2_eq_span_remba {d : ℕ} (h2 : IsUnit (2 : k)) (h3 : IsUnit (3 : k))
    (b : Module.Basis (Fin d) k V) (n : ℕ) :
    IdealS2 k V n = Submodule.span k (rembaSet0 b n ∪ rembaSet1Ne b n ∪ rembaSet2 b n) := by
  let R := Submodule.span k (rembaSet0 b n ∪ rembaSet1Ne b n ∪ rembaSet2 b n)
  refine le_antisymm ?_ ?_
  · rw [IdealS2_eq_span_symmetrized h2 h3 b n, Submodule.span_le]
    rintro _ ⟨f, x, y, z, hxy, hyz, i, j, l, hij, hjl, rfl⟩
    let T := triangleTprod (k := k) (b ∘ f) hxy hyz
    let S₁ (a c : Fin d) := T (b a) (b a) (b c) + T (b a) (b c) (b a) + T (b c) (b a) (b a)
    have hS₁ {u : TensorS2 k V n} {a c : Fin d} (hac : a ≠ c) (heq : u = S₁ a c + S₁ a c) :
        u ∈ R :=
      let h1 : S₁ a c ∈ R :=
        Submodule.subset_span (Or.inl (Or.inr ⟨f, x, y, z, hxy, hyz, a, c, hac, rfl⟩))
      heq ▸ add_mem h1 h1
    rcases eq_or_lt_of_le hij with rfl | hij' <;> rcases eq_or_lt_of_le hjl with rfl | hjl'
    · have h0 : T (b i) (b i) (b i) ∈ R :=
        Submodule.subset_span (Or.inl (Or.inl ⟨f, x, y, z, hxy, hyz, i, rfl⟩))
      exact add_mem (add_mem (add_mem (add_mem (add_mem h0 h0) h0) h0) h0) h0
    · exact hS₁ (ne_of_lt hjl') (by dsimp only [T, S₁]; abel)
    · exact hS₁ (ne_of_lt hij').symm (by dsimp only [T, S₁]; abel)
    · exact Submodule.subset_span (Or.inr ⟨f, x, y, z, hxy, hyz, i, j, l, hij', hjl', rfl⟩)
  · rw [Submodule.span_le]; rintro t ((⟨f, x, y, z, hxy, hyz, i, rfl⟩ |
      ⟨f, x, y, z, hxy, hyz, i, j, _, rfl⟩) | ⟨f, x, y, z, hxy, hyz, i, j, l, _, _, rfl⟩)
    exacts [triangleTprod_same_mem_idealS2 (b ∘ f) hxy hyz (b i),
      equ1_mem_idealS2 h2 (b ∘ f) hxy hyz (b i) (b j),
      equ2_mem_idealS2 (b ∘ f) hxy hyz (b i) (b j) (b l)]
section FieldGenerators
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
theorem equ1_mem_idealS2_of_ringChar_ne_two (hchar2 : ringChar K ≠ 2) {n : ℕ} (f : sym2LT n → W)
    {x y z : Fin n} (hxy : x < y) (hyz : y < z) (u v : W) :
    triangleTprod (k := K) f hxy hyz u u v + triangleTprod (k := K) f hxy hyz u v u +
      triangleTprod (k := K) f hxy hyz v u u ∈ IdealS2 K W n :=
  equ1_mem_idealS2 (isUnit_two_of_ringChar_ne hchar2) f hxy hyz u v
theorem IdealS2_eq_span_symmetrized_of_ringChar_ne (hchar2 : ringChar K ≠ 2)
    (hchar3 : ringChar K ≠ 3) {d : ℕ} (b : Module.Basis (Fin d) K W) (n : ℕ) :
    IdealS2 K W n = Submodule.span K (symmetrizedGenSet b n) :=
  IdealS2_eq_span_symmetrized (isUnit_two_of_ringChar_ne hchar2)
    (isUnit_three_of_ringChar_ne hchar3) b n
theorem IdealS2_three_eq_span_symmetrized_of_ringChar_ne (hchar2 : ringChar K ≠ 2)
    (hchar3 : ringChar K ≠ 3) {d : ℕ} (b : Module.Basis (Fin d) K W) :
    IdealS2 K W 3 = Submodule.span K (symmetrizedGenSetFin3 b) :=
  IdealS2_three_eq_span_symmetrized (isUnit_two_of_ringChar_ne hchar2)
    (isUnit_three_of_ringChar_ne hchar3) b
theorem IdealS2_eq_span_remba_of_ringChar_ne (hchar2 : ringChar K ≠ 2) (hchar3 : ringChar K ≠ 3)
    {d : ℕ} (b : Module.Basis (Fin d) K W) (n : ℕ) :
    IdealS2 K W n = Submodule.span K (rembaSet0 b n ∪ rembaSet1Ne b n ∪ rembaSet2 b n) :=
  IdealS2_eq_span_remba (isUnit_two_of_ringChar_ne hchar2)
    (isUnit_three_of_ringChar_ne hchar3) b n
end FieldGenerators
theorem remba_strict_lt_not_eq_idealS2 :
    let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
    ringChar ℚ ≠ 2 ∧ ringChar ℚ ≠ 3 ∧ Module.finrank ℚ (Fin 2 → ℚ) = 2 ∧
      Submodule.span ℚ (rembaSet0 b 3 ∪ rembaSet1StrictLT b 3 ∪ rembaSet2 b 3) <
        IdealS2 ℚ (Fin 2 → ℚ) 3 := by
  intro b; have ⟨h2, h3⟩ : ringChar ℚ ≠ 2 ∧ ringChar ℚ ≠ 3 := by simp
  refine ⟨h2, h3, Module.finrank_fin_fun ℚ, lt_of_le_of_ne ?_ ?_⟩
  · rw [IdealS2_eq_span_remba_of_ringChar_ne h2 h3 b 3]; refine Submodule.span_mono fun t ↦ ?_
    rintro ((ht0 | ⟨f, x, y, z, hxy, hyz, i, j, hij, rfl⟩) | ht2)
    exacts [Or.inl (Or.inl ht0),
      Or.inl (Or.inr ⟨f, x, y, z, hxy, hyz, i, j, ne_of_lt hij, rfl⟩), Or.inr ht2]
  · intro heq; let p01 : sym2LT 3 := ⟨(0, 1), by decide⟩
    let φ : TensorS2 ℚ (Fin 2 → ℚ) 3 →ₗ[ℚ] ℚ := PiTensorProduct.lift
      ((MultilinearMap.mkPiRing ℚ (sym2LT 3) (1 : ℚ)).compLinearMap fun p ↦
        if p = p01 then LinearMap.proj (0 : Fin 2) else LinearMap.proj (1 : Fin 2))
    have hφ (g : sym2LT 3 → (Fin 2 → ℚ)) :
        φ (⨂ₜ[ℚ] p, g p) = ∏ p : sym2LT 3, (if p = p01 then g p 0 else g p 1) := by
      simp only [φ, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
      exact Finset.prod_congr rfl fun p _ ↦ by split_ifs <;> rfl
    have hz (g : sym2LT 3 → (Fin 2 → ℚ)) (p : sym2LT 3)
        (hp : (if p = p01 then g p 0 else g p 1) = 0) : φ (⨂ₜ[ℚ] q, g q) = 0 :=
      (hφ g).trans (Finset.prod_eq_zero (Finset.mem_univ p) hp)
    have hker : Submodule.span ℚ (rembaSet0 b 3 ∪ rembaSet1StrictLT b 3 ∪ rembaSet2 b 3) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro t ((⟨f, x, y, z, hxy, hyz, i, rfl⟩ |
        ⟨f, x, y, z, hxy, hyz, i, j, hij, rfl⟩) | ⟨_, _, _, _, _, _, i, j, l, hij, hjl, _⟩)
      · obtain ⟨rfl, rfl, rfl⟩ : x = 0 ∧ y = 1 ∧ z = 2 := by omega
        change φ _ = 0; rw [triangleTprod_def]; fin_cases i
        exacts [hz _ ⟨(0, 2), by decide⟩ (by simp [p01, b]), hz _ p01 (by simp [p01, b])]
      · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : x = 0 ∧ y = 1 ∧ z = 2 ∧ i = 0 ∧ j = 1 := by omega
        change φ _ = 0; rw [map_add, map_add, triangleTprod_def, triangleTprod_def,
          triangleTprod_def, hz _ ⟨(0, 2), by decide⟩ (by simp [p01, b]),
          hz _ ⟨(1, 2), by decide⟩ (by simp [p01, b]), hz _ p01 (by simp [p01, b])]; ring
      · omega
    let w : TensorS2 ℚ (Fin 2 → ℚ) 3 := simpleTensorMatrix fun _ _ _ ↦ fun _ ↦ (1 : ℚ)
    have hw : w ∈ IdealS2 ℚ (Fin 2 → ℚ) 3 :=
      simpleTensorMatrix_mem_idealS2 (i := 0) (j := 1) (l := 2) (by decide) (by decide) rfl rfl
    have hw1 : φ w = 1 := by
      dsimp only [w]; rw [simpleTensorMatrix_def, hφ]
      exact Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> rfl
    exact one_ne_zero (hw1.symm.trans (hker (heq.symm ▸ hw)))
end PolarizationAndGenerators
/-- Update a `d`-edge partition of $K_n$ on `x < y < z` with colors `(cxy, cxz, cyz)`. -/
noncomputable def EdgePartition.triangleUpdate {d n : ℕ}
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n} (hxy : x < y) (hyz : y < z)
    (cxy cxz cyz : Fin d) : EdgePartition (⊤ : SimpleGraph (Fin n)) d :=
  (edgePartitionEquivSym2LTFun d n).symm (Papers.arxiv_2102_09422.triangleUpdate
    (edgePartitionEquivSym2LTFun d n P) hxy hyz cxy cxz cyz)
section EdgePartitionTriangleAPI
variable {d n : ℕ} (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n}
  (hxy : x < y) (hyz : y < z)
theorem EdgePartition.triangleUpdate_def (cxy cxz cyz : Fin d) :
    P.triangleUpdate hxy hyz cxy cxz cyz = (edgePartitionEquivSym2LTFun d n).symm
      (Papers.arxiv_2102_09422.triangleUpdate (edgePartitionEquivSym2LTFun d n P)
        hxy hyz cxy cxz cyz) := by rfl
private lemma edgePartition_triangleUpdate_symm (cxy cxz cyz : Fin d) (p : sym2LT n) :
    (P.triangleUpdate hxy hyz cxy cxz cyz).toEdgeLabeling ((edgeEquivSym2LT n).symm p) =
      Papers.arxiv_2102_09422.triangleUpdate (edgePartitionEquivSym2LTFun d n P)
        hxy hyz cxy cxz cyz p := by
  rw [← edgePartitionEquivSym2LTFun_apply, EdgePartition.triangleUpdate_def, Equiv.apply_symm_apply]
@[simp] theorem EdgePartition.triangleUpdate_toEdgeLabeling_xy (cxy cxz cyz : Fin d) :
    (P.triangleUpdate hxy hyz cxy cxz cyz).toEdgeLabeling ⟨s(x, y), ne_of_lt hxy⟩ = cxy := by
  simpa using edgePartition_triangleUpdate_symm P hxy hyz cxy cxz cyz ⟨(x, y), hxy⟩
@[simp] theorem EdgePartition.triangleUpdate_toEdgeLabeling_xz (cxy cxz cyz : Fin d) :
    (P.triangleUpdate hxy hyz cxy cxz cyz).toEdgeLabeling
      ⟨s(x, z), ne_of_lt (hxy.trans hyz)⟩ = cxz := by
  simpa using edgePartition_triangleUpdate_symm P hxy hyz cxy cxz cyz ⟨(x, z), hxy.trans hyz⟩
@[simp] theorem EdgePartition.triangleUpdate_toEdgeLabeling_yz (cxy cxz cyz : Fin d) :
    (P.triangleUpdate hxy hyz cxy cxz cyz).toEdgeLabeling ⟨s(y, z), ne_of_lt hyz⟩ = cyz := by
  simpa using edgePartition_triangleUpdate_symm P hxy hyz cxy cxz cyz ⟨(y, z), hyz⟩
theorem EdgePartition.triangleUpdate_toEdgeLabeling_of_ne (cxy cxz cyz : Fin d)
    {e : (⊤ : SimpleGraph (Fin n)).edgeSet} (h₁ : e.1 ≠ s(x, y)) (h₂ : e.1 ≠ s(x, z))
    (h₃ : e.1 ≠ s(y, z)) : (P.triangleUpdate hxy hyz cxy cxz cyz).toEdgeLabeling e =
      P.toEdgeLabeling e := by
  let p := edgeEquivSym2LT n e
  have he : e = (edgeEquivSym2LT n).symm p := (Equiv.symm_apply_apply _ e).symm
  rw [he, edgePartition_triangleUpdate_symm, triangleUpdate_of_ne]; · simp
  exacts [fun hp ↦ h₁ (by rw [he, hp]; simp), fun hp ↦ h₂ (by rw [he, hp]; simp),
    fun hp ↦ h₃ (by rw [he, hp]; simp)]
@[simp] theorem EdgePartition.triangleUpdate_self :
    P.triangleUpdate hxy hyz (P.toEdgeLabeling ⟨s(x, y), ne_of_lt hxy⟩)
      (P.toEdgeLabeling ⟨s(x, z), ne_of_lt (hxy.trans hyz)⟩)
      (P.toEdgeLabeling ⟨s(y, z), ne_of_lt hyz⟩) = P := by
  have h {a b : Fin n} (hab : a < b) : P.toEdgeLabeling ⟨s(a, b), ne_of_lt hab⟩ =
      edgePartitionEquivSym2LTFun d n P ⟨(a, b), hab⟩ := by simp
  rw [EdgePartition.triangleUpdate_def, h hxy, h (hxy.trans hyz), h hyz,
    Papers.arxiv_2102_09422.triangleUpdate_self, Equiv.symm_apply_apply]
end EdgePartitionTriangleAPI
@[simp] theorem partitionTensor_triangleUpdate {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n} (hxy : x < y) (hyz : y < z)
    (cxy cxz cyz : Fin d) : partitionTensor b (P.triangleUpdate hxy hyz cxy cxz cyz) =
      triangleTprod (k := k) (b ∘ edgePartitionEquivSym2LTFun d n P) hxy hyz
        (b cxy) (b cxz) (b cyz) := by
  rw [partitionTensor_def, triangleTprod_def]; congr 1; ext p
  rw [edgePartition_triangleUpdate_symm]
  exact congrFun (comp_triangleUpdate b _ hxy hyz cxy cxz cyz) p
namespace LambdaS2
section QuotientRelationsAndCycles
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
theorem mkQ_triangle_six_sum_eq_zero {n : ℕ} (f : sym2LT n → V) {x y z : Fin n} (hxy : x < y)
    (hyz : y < z) (u v w : V) : mkQ k V n (triangleTprod (k := k) f hxy hyz u v w) +
        mkQ k V n (triangleTprod (k := k) f hxy hyz u w v) +
      mkQ k V n (triangleTprod (k := k) f hxy hyz v u w) +
        mkQ k V n (triangleTprod (k := k) f hxy hyz w u v) +
      mkQ k V n (triangleTprod (k := k) f hxy hyz v w u) +
        mkQ k V n (triangleTprod (k := k) f hxy hyz w v u) = 0 := by
  simpa only [← map_add, mkQ_eq_zero_iff] using equ2_mem_idealS2 f hxy hyz u v w
theorem mkQ_triangle_three_sum_eq_zero {n : ℕ} (h2 : IsUnit (2 : k)) (f : sym2LT n → V)
    {x y z : Fin n} (hxy : x < y) (hyz : y < z) (u v : V) :
    mkQ k V n (triangleTprod (k := k) f hxy hyz u u v) +
      mkQ k V n (triangleTprod (k := k) f hxy hyz u v u) +
      mkQ k V n (triangleTprod (k := k) f hxy hyz v u u) = 0 := by
  rw [← map_add, ← map_add, mkQ_eq_zero_iff]; exact equ1_mem_idealS2 h2 f hxy hyz u v
theorem triangle_six_sum_eq_zero {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n} (hxy : x < y) (hyz : y < z)
    (c₁ c₂ c₃ : Fin d) : partitionGen b (P.triangleUpdate hxy hyz c₁ c₂ c₃) +
        partitionGen b (P.triangleUpdate hxy hyz c₁ c₃ c₂) +
      partitionGen b (P.triangleUpdate hxy hyz c₂ c₁ c₃) +
        partitionGen b (P.triangleUpdate hxy hyz c₃ c₁ c₂) +
      partitionGen b (P.triangleUpdate hxy hyz c₂ c₃ c₁) +
        partitionGen b (P.triangleUpdate hxy hyz c₃ c₂ c₁) = 0 := by
  simp only [partitionGen_def, partitionTensor_triangleUpdate]
  exact mkQ_triangle_six_sum_eq_zero _ hxy hyz (b c₁) (b c₂) (b c₃)
theorem triangle_three_sum_eq_zero {d n : ℕ} (h2 : IsUnit (2 : k)) (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {x y z : Fin n} (hxy : x < y) (hyz : y < z)
    (r c : Fin d) : partitionGen b (P.triangleUpdate hxy hyz r r c) +
      partitionGen b (P.triangleUpdate hxy hyz r c r) +
      partitionGen b (P.triangleUpdate hxy hyz c r r) = 0 := by
  simp only [partitionGen_def, partitionTensor_triangleUpdate]
  exact mkQ_triangle_three_sum_eq_zero h2 _ hxy hyz (b r) (b c)
private lemma exists_sorted_triple_eq {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : α, x < y ∧ y < z ∧ ({x, y, z} : Set α) = {a, b, c} := by
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hbc.lt_or_gt with h2 | h2 <;>
    rcases hac.lt_or_gt with h3 | h3
  exacts [⟨a, b, c, h1, h2, rfl⟩, (lt_asymm (h1.trans h2) h3).elim,
    ⟨a, c, b, h3, h2, by ext; simp; tauto⟩, ⟨c, a, b, h3, h1, by ext; simp; tauto⟩,
    ⟨b, a, c, h1, h3, by ext; simp; tauto⟩, ⟨b, c, a, h2, h3, by ext; simp; tauto⟩,
    (lt_asymm (h2.trans h1) h3).elim, ⟨c, b, a, h2, h1, by ext; simp; tauto⟩]
private lemma mono_triangle_mem_idealS2 {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {r : Fin d} {u₁ u₂ u₃ : Fin n}
    (h₁₂ : (P.comp r).Adj u₁ u₂) (h₂₃ : (P.comp r).Adj u₂ u₃) (h₁₃ : (P.comp r).Adj u₁ u₃) :
    partitionGen b P = 0 := by
  rw [partitionGen_def, mkQ_eq_zero_iff, partitionTensor_def]
  obtain ⟨x, y, z, hxy, hyz, hset⟩ := exists_sorted_triple_eq h₁₂.ne h₁₃.ne h₂₃.ne
  have hcol {a m : Fin n} (ham : a < m) (ha : a ∈ ({x, y, z} : Set (Fin n)))
      (hm : m ∈ ({x, y, z} : Set (Fin n))) :
      P.toEdgeLabeling ((edgeEquivSym2LT n).symm ⟨(a, m), ham⟩) = r := by
    have hne : a ≠ m := ne_of_lt ham; rw [hset] at ha hm
    rw [edgeEquivSym2LT_symm_apply, P.toEdgeLabeling_eq_iff, mem_edgeSet]; dsimp only
    rcases ha with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne | exact h₁₂ | exact h₁₂.symm
      | exact h₂₃ | exact h₂₃.symm | exact h₁₃ | exact h₁₃.symm
  exact tprod_mem_idealS2 hxy hyz
    (congrArg b ((hcol hxy (by simp) (by simp)).trans
      (hcol (hxy.trans hyz) (by simp) (by simp)).symm))
    (congrArg b ((hcol (hxy.trans hyz) (by simp) (by simp)).trans
      (hcol hyz (by simp) (by simp)).symm))
private lemma chord_vanishing {d n : ℕ} (hu2 : IsUnit (2 : k)) (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) {r : Fin d} {u₁ u₂ u₃ : Fin n} (h₁₃ : u₁ ≠ u₃)
    (h₁₂ : (P.comp r).Adj u₁ u₂) (h₂₃ : (P.comp r).Adj u₂ u₃)
    (hshort : ∀ Q : EdgePartition (⊤ : SimpleGraph (Fin n)) d, (Q.comp r).Adj u₁ u₃ →
      (∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet, e.1 ≠ s(u₁, u₂) → e.1 ≠ s(u₂, u₃) →
        e.1 ≠ s(u₁, u₃) → Q.toEdgeLabeling e = P.toEdgeLabeling e) → partitionGen b Q = 0) :
    partitionGen b P = 0 := by
  obtain ⟨x, y, z, hxy, hyz, hset⟩ := exists_sorted_triple_eq h₁₂.ne h₁₃ h₂₃.ne
  have hxz : x < z := hxy.trans hyz
  have hface {a m : Fin n} (ham : a ≠ m) (ha : a ∈ ({x, y, z} : Set (Fin n)))
      (hm : m ∈ ({x, y, z} : Set (Fin n))) :
      s(a, m) = s(u₁, u₂) ∨ s(a, m) = s(u₂, u₃) ∨ s(a, m) = s(u₁, u₃) := by
    rw [hset] at ha hm; rcases ha with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl
    all_goals first | exact absurd rfl ham | simp [Sym2.eq_swap]
  have hr_of_ne {a m : Fin n} (ham : a < m) (ha : a ∈ ({x, y, z} : Set (Fin n)))
      (hm : m ∈ ({x, y, z} : Set (Fin n))) (hne : s(a, m) ≠ s(u₁, u₃)) :
      P.toEdgeLabeling ⟨s(a, m), ne_of_lt ham⟩ = r := by
    rw [P.toEdgeLabeling_eq_iff, mem_edgeSet]; rcases hface (ne_of_lt ham) ha hm with h | h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h₁₂, h₁₂.symm]
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h₂₃, h₂₃.symm]
    · exact (hne h).elim
  have hzero (c₁ c₂ c₃ : Fin d) {a m : Fin n} (ham : a < m) (hs : s(u₁, u₃) = s(a, m))
      (hl : (P.triangleUpdate hxy hyz c₁ c₂ c₃).toEdgeLabeling ⟨s(a, m), ne_of_lt ham⟩ = r) :
      partitionGen b (P.triangleUpdate hxy hyz c₁ c₂ c₃) = 0 :=
    hshort _ ((mem_edgeSet (G := _)).mp (hs ▸ (EdgePartition.toEdgeLabeling_eq_iff _ _ r).mp hl))
      fun e he1 he2 he3 ↦ P.triangleUpdate_toEdgeLabeling_of_ne hxy hyz c₁ c₂ c₃
        (by rcases hface (ne_of_lt hxy) (by simp) (by simp) with h | h | h <;> rwa [h])
        (by rcases hface (ne_of_lt hxz) (by simp) (by simp) with h | h | h <;> rwa [h])
        (by rcases hface (ne_of_lt hyz) (by simp) (by simp) with h | h | h <;> rwa [h])
  have hP_eq (c₁ c₂ c₃ : Fin d) (h1 : P.toEdgeLabeling ⟨s(x, y), ne_of_lt hxy⟩ = c₁)
      (h2 : P.toEdgeLabeling ⟨s(x, z), ne_of_lt hxz⟩ = c₂)
      (h3 : P.toEdgeLabeling ⟨s(y, z), ne_of_lt hyz⟩ = c₃) :
      P = P.triangleUpdate hxy hyz c₁ c₂ c₃ := by
    conv_lhs => rw [← P.triangleUpdate_self hxy hyz]
    rw [h1, h2, h3]
  have hchord : s(u₁, u₃) = s(x, y) ∨ s(u₁, u₃) = s(x, z) ∨ s(u₁, u₃) = s(y, z) := by
    have hu₁ : u₁ ∈ ({x, y, z} : Set (Fin n)) := hset.symm ▸ by simp
    have hu₃ : u₃ ∈ ({x, y, z} : Set (Fin n)) := hset.symm ▸ by simp
    rcases hu₁ with rfl | rfl | rfl <;> rcases hu₃ with rfl | rfl | rfl
    all_goals first | exact absurd rfl h₁₃ | simp [Sym2.eq_swap]
  have hs₁ : s(x, y) ≠ s(x, z) := by simp [Fin.ext_iff]; omega
  have hs₂ : s(x, y) ≠ s(y, z) := by simp [Fin.ext_iff]; omega
  have hs₃ : s(x, z) ≠ s(y, z) := by simp [Fin.ext_iff]; omega
  rcases hchord with hs | hs | hs
  · have h3 := triangle_three_sum_eq_zero hu2 b P hxy hyz r
      (P.toEdgeLabeling ⟨s(x, y), ne_of_lt hxy⟩)
    rw [hzero r r _ hxy hs (by simp), hzero r _ r hxy hs (by simp), zero_add, zero_add] at h3
    rwa [hP_eq _ r r rfl (hr_of_ne hxz (by simp) (by simp) (hs ▸ hs₁.symm))
      (hr_of_ne hyz (by simp) (by simp) (hs ▸ hs₂.symm))]
  · have h3 := triangle_three_sum_eq_zero hu2 b P hxy hyz r
      (P.toEdgeLabeling ⟨s(x, z), ne_of_lt hxz⟩)
    rw [hzero r r _ hxz hs (by simp), hzero _ r r hxz hs (by simp), zero_add, add_zero] at h3
    rwa [hP_eq r _ r (hr_of_ne hxy (by simp) (by simp) (hs ▸ hs₁)) rfl
      (hr_of_ne hyz (by simp) (by simp) (hs ▸ hs₃.symm))]
  · have h3 := triangle_three_sum_eq_zero hu2 b P hxy hyz r
      (P.toEdgeLabeling ⟨s(y, z), ne_of_lt hyz⟩)
    rw [hzero r _ r hyz hs (by simp), hzero _ r r hyz hs (by simp), add_zero, add_zero] at h3
    rwa [hP_eq r r _ (hr_of_ne hxy (by simp) (by simp) (hs ▸ hs₂))
      (hr_of_ne hxz (by simp) (by simp) (hs ▸ hs₃)) rfl]
theorem partitionGen_eq_zero_of_not_isCycleFree {d n : ℕ} (h2 : IsUnit (2 : k))
    (b : Module.Basis (Fin d) k V) {P : EdgePartition (⊤ : SimpleGraph (Fin n)) d}
    (hP : ¬ P.IsCycleFree) : partitionGen b P = 0 := by
  rw [EdgePartition.isCycleFree_iff] at hP; push Not at hP; obtain ⟨r, hr⟩ := hP
  unfold SimpleGraph.IsAcyclic at hr; push Not at hr; obtain ⟨v₀, p₀, hp₀⟩ := hr
  suffices ∀ (ℓ : ℕ) {Q : EdgePartition (⊤ : SimpleGraph (Fin n)) d} {v : Fin n}
      (p : (Q.comp r).Walk v v), p.IsCycle → p.length = ℓ → partitionGen b Q = 0 from
    this p₀.length p₀ hp₀ rfl
  intro ℓ; induction ℓ using Nat.strong_induction_on with | ind ℓ ih =>
  intro Q v p hp hlen; cases p with
  | nil => exact absurd hp.three_le_length (by simp)
  | @cons _ u₂ _ h₁₂ p₁ => cases p₁ with
    | nil => exact absurd hp.three_le_length (by simp)
    | @cons _ u₃ _ h₂₃ p₂ => cases p₂ with
      | nil => exact absurd hp.three_le_length (by simp)
      | @cons _ u₄ _ h₃₄ q₁ =>
        let q : (Q.comp r).Walk u₃ v := Walk.cons h₃₄ q₁
        by_cases hadj₁₃ : (Q.comp r).Adj v u₃
        · exact mono_triangle_mem_idealS2 b Q h₁₂ h₂₃ hadj₁₃
        · have ⟨hu₂_q, hq_nodup⟩ := List.nodup_cons.mp (hp.support_nodup : (u₂ :: q.support).Nodup)
          have hv₃ : v ≠ u₃ := fun h ↦ (List.nodup_cons.mp hq_nodup).1 (h ▸ q₁.end_mem_support)
          refine chord_vanishing h2 b Q hv₃ h₁₂ h₂₃ fun Q' hQ'adj hQ'eq ↦ ?_
          have hq_edges : ∀ e, e ∈ q.edges → e ∈ (Q'.comp r).edgeSet := fun e he ↦ by
            have heQ : e ∈ (Q.comp r).edgeSet := q.edges_subset_edgeSet he
            have heTop : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := edgeSet_mono (Q.comp_le r) heQ
            have h1 : e ≠ s(v, u₂) := fun h ↦
              hu₂_q (q.mem_support_of_mem_edges he (h ▸ Sym2.mem_iff.mpr (Or.inr rfl)))
            have h2' : e ≠ s(u₂, u₃) := fun h ↦
              hu₂_q (q.mem_support_of_mem_edges he (h ▸ Sym2.mem_iff.mpr (Or.inl rfl)))
            have h3 : e ≠ s(v, u₃) := fun h ↦ hadj₁₃ ((mem_edgeSet (G := Q.comp r)).mp (h ▸ heQ))
            rw [← Q'.toEdgeLabeling_eq_iff ⟨e, heTop⟩ r, hQ'eq ⟨e, heTop⟩ h1 h2' h3,
              Q.toEdgeLabeling_eq_iff]; exact heQ
          let p' : (Q'.comp r).Walk v v := Walk.cons hQ'adj (q.transfer (Q'.comp r) hq_edges)
          have hq_tr : q.edges.Nodup :=
            (List.nodup_cons.mp (List.nodup_cons.mp hp.isTrail.edges_nodup).2).2
          have hv₃_not_q : s(v, u₃) ∉ q.edges := fun h ↦
            hadj₁₃ ((mem_edgeSet (G := Q.comp r)).mp (q.edges_subset_edgeSet h))
          have hp'_tr : p'.IsTrail := ⟨by
            simp only [p', Walk.edges_cons, Walk.edges_transfer]
            exact List.nodup_cons.mpr ⟨hv₃_not_q, hq_tr⟩⟩
          have hp'_nd : p'.support.tail.Nodup := by
            simp only [p', Walk.support_cons, List.tail_cons, Walk.support_transfer]
            exact hq_nodup
          have hp'_lt : p'.length < ℓ := by
            dsimp only [p', q] at *; rw [← hlen]
            simp only [Walk.length_cons, Walk.length_transfer]; omega
          exact ih p'.length hp'_lt p' ⟨⟨hp'_tr, by dsimp only [p']; rintro ⟨⟩⟩, hp'_nd⟩ rfl
theorem partitionGen_eq_zero_of_not_isCycleFree_of_ringChar_ne_two {K W : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup W] [Module K W] {d n : ℕ} (b : Module.Basis (Fin d) K W)
    {P : EdgePartition (⊤ : SimpleGraph (Fin n)) d} (hP : ¬ P.IsCycleFree) : partitionGen b P = 0 :=
  partitionGen_eq_zero_of_not_isCycleFree (isUnit_two_of_ringChar_ne hchar2) b hP
theorem partitionGen_eq_zero_of_not_isHomogeneous {d : ℕ} (h2 : IsUnit (2 : k))
    (b : Module.Basis (Fin d) k V) {P : EdgePartition (⊤ : SimpleGraph (Fin (2 * d))) d}
    (hP : ¬ P.IsHomogeneous) : partitionGen b P = 0 := by
  rw [EdgePartition.isHomogeneous_def] at hP; push Not at hP; obtain ⟨i, j, hij⟩ := hP
  have hd : 0 < d := i.pos; have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  have hsum : ∑ c : Fin d, (P.comp c).edgeSet.ncard = d * (2 * d - 1) := by
    rw [P.sum_ncard_edgeSet_comp, ← coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right,
      Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
  have hex : ∃ c : Fin d, 2 * d ≤ (P.comp c).edgeSet.ncard := by
    by_contra hle; push Not at hle
    have hall := (Finset.sum_eq_sum_iff_of_le fun c _ ↦
        (by have := hle c; omega : (P.comp c).edgeSet.ncard ≤ 2 * d - 1)).mp
      (hsum.trans (by simp : ∑ _c : Fin d, (2 * d - 1) = d * (2 * d - 1)).symm)
    exact hij ((hall i (Finset.mem_univ i)).trans (hall j (Finset.mem_univ j)).symm)
  obtain ⟨c, hc⟩ := hex; refine partitionGen_eq_zero_of_not_isCycleFree h2 b fun hcf ↦ ?_
  rw [EdgePartition.isCycleFree_iff] at hcf; exact not_isAcyclic_of_ncard_edgeSet_ge
    (by simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using hc) (hcf c)
theorem span_homCycleFree_partitionGen {d : ℕ} (h2 : IsUnit (2 : k))
    (b : Module.Basis (Fin d) k V) :
    Submodule.span k (Set.range fun P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d ↦
      partitionGen b P.1) = ⊤ := by
  rw [eq_top_iff, ← span_range_partitionGen b (2 * d), Submodule.span_le]; rintro _ ⟨P, rfl⟩
  by_cases hhom : P.IsHomogeneous
  · by_cases hcf : P.IsCycleFree
    · exact Submodule.subset_span ⟨⟨P, hhom, hcf⟩, rfl⟩
    · rw [partitionGen_eq_zero_of_not_isCycleFree h2 b hcf]; exact Submodule.zero_mem _
  · rw [partitionGen_eq_zero_of_not_isHomogeneous h2 b hhom]; exact Submodule.zero_mem _
theorem span_homCycleFree_partitionGen_of_ringChar_ne_two {K W : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup W] [Module K W] {d : ℕ} (b : Module.Basis (Fin d) K W) :
    Submodule.span K (Set.range fun P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d ↦
      partitionGen b P.1) = ⊤ :=
  span_homCycleFree_partitionGen (isUnit_two_of_ringChar_ne hchar2) b
end QuotientRelationsAndCycles

private lemma exists_basis_with_vec {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {ω : W} (hω : ω ≠ 0) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) K W) (c₀ : Fin d), b c₀ = ω := by
  classical have hs : LinearIndepOn K id ({ω} : Set W) := LinearIndepOn.singleton hω
  let B := Module.Basis.extend hs
  have : Finite (hs.extend (Set.subset_univ _)) := Module.Finite.finite_basis B
  let _ := Fintype.ofFinite (hs.extend (Set.subset_univ _))
  let e := Fintype.equivFin (hs.extend (Set.subset_univ _))
  let x₀ : hs.extend (Set.subset_univ _) := ⟨ω, hs.subset_extend (Set.subset_univ _) rfl⟩
  exact ⟨_, B.reindex e, e x₀, by simp [B, x₀]⟩
private lemma partitionTensorBasis_repr_eq_monomial {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {d n : ℕ} (b : Module.Basis (Fin d) R M)
    (x : TensorS2 R M n) (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    (partitionTensorBasis b n).repr x P = monomialLinearMap b P x := by
  classical conv_rhs => rw [← (partitionTensorBasis b n).sum_repr x]
  simp [partitionTensorBasis_apply, map_sum, map_smul, monomialLinearMap_partitionTensor]

section RepeatedEntriesAndHighDegree
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
theorem mkQ_tprod_eq_zero_of_ncard_eq_ge (hchar2 : ringChar k ≠ 2) {n : ℕ} (hn : 3 ≤ n) (ω : V)
    (v : sym2LT n → V) (hncard : n ≤ {p : sym2LT n | v p = ω}.ncard) :
    mkQ k V n (⨂ₜ[k] p, v p) = 0 := by
  classical let S : Finset (sym2LT n) := {p : sym2LT n | v p = ω}
  have hS_coe : (S : Set (sym2LT n)) = {p : sym2LT n | v p = ω} := by ext p; simp [S]
  have hcardS : n ≤ #S := by rwa [← hS_coe, Set.ncard_coe_finset] at hncard
  by_cases hω : ω = 0
  · obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    rw [MultilinearMap.map_coord_zero (PiTensorProduct.tprod k) p₀
      (by simpa [S, hω] using hp₀ : v p₀ = 0), map_zero]
  · let W : Submodule k V := Submodule.span k (insert ω (Set.range v))
    have : FiniteDimensional k W :=
      FiniteDimensional.span_of_finite k ((Set.finite_range v).insert ω)
    let ωW : W := ⟨ω, Submodule.subset_span (Set.mem_insert ω _)⟩
    let vW : sym2LT n → W := fun p ↦ ⟨v p, Submodule.subset_span (Set.mem_insert_of_mem ω ⟨p, rfl⟩)⟩
    have hmap : mkQ k V n (⨂ₜ[k] p, v p) = mapLinear W.subtype (mkQ k W n (⨂ₜ[k] p, vW p)) := by
      rw [mapLinear_mkQ, TensorS2.mapLinear_tprod]; rfl
    rw [hmap]; suffices mkQ k W n (⨂ₜ[k] p, vW p) = 0 by rw [this, map_zero]
    obtain ⟨d, bW, c₀, hc₀⟩ :=
      exists_basis_with_vec (K := k) (ω := ωW) fun h ↦ hω (congrArg Subtype.val h)
    let t : TensorS2 k W n := ⨂ₜ[k] p, vW p
    change mkQ k W n t = 0; conv_lhs => rw [← (partitionTensorBasis bW n).sum_repr t]
    rw [map_sum]; refine Finset.sum_eq_zero fun P _ ↦ ?_
    rw [partitionTensorBasis_apply, map_smul, ← partitionGen_def,
      partitionTensorBasis_repr_eq_monomial]
    by_cases hmon : monomialLinearMap bW P t = 0
    · rw [hmon, zero_smul]
    · suffices partitionGen bW P = 0 by rw [this, smul_zero]
      dsimp only [t] at hmon; rw [monomialLinearMap_tprod] at hmon
      have hall := Finset.prod_ne_zero_iff.mp hmon
      let emb : sym2LT n → Sym2 (Fin n) := fun p ↦ ((edgeEquivSym2LT n).symm p).1
      have hemb_inj : Function.Injective emb :=
        Subtype.val_injective.comp (edgeEquivSym2LT n).symm.injective
      have hsub : emb '' (S : Set (sym2LT n)) ⊆ (P.comp c₀).edgeSet := by
        rintro _ ⟨p, hpS, rfl⟩
        have hvp : vW p = bW c₀ := hc₀.symm ▸ Subtype.ext (by simpa [vW, S] using hpS)
        have hnz := hall p (Finset.mem_univ p)
        rw [hvp, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at hnz
        split_ifs at hnz with hcol
        exacts [(P.toEdgeLabeling_eq_iff _ c₀).mp hcol.symm, (hnz rfl).elim]
      have hncard' : n ≤ (P.comp c₀).edgeSet.ncard := by
        have hle := Set.ncard_le_ncard hsub
        rw [Set.ncard_image_of_injective _ hemb_inj, Set.ncard_coe_finset] at hle
        exact hcardS.trans hle
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      refine partitionGen_eq_zero_of_not_isCycleFree_of_ringChar_ne_two hchar2 bW fun hcf ↦ ?_
      rw [EdgePartition.isCycleFree_iff] at hcf; exact not_isAcyclic_of_ncard_edgeSet_ge
        (by simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using hncard') (hcf c₀)
theorem mkQ_tprod_eq_zero_of_card_eq_ge (hchar2 : ringChar k ≠ 2) {n : ℕ} (hn : 3 ≤ n) (ω : V)
    (v : sym2LT n → V) [DecidablePred fun p : sym2LT n ↦ v p = ω]
    (hcard : n ≤ #{p : sym2LT n | v p = ω}) : mkQ k V n (⨂ₜ[k] p, v p) = 0 :=
  mkQ_tprod_eq_zero_of_ncard_eq_ge hchar2 hn ω v (by simpa [← Set.ncard_coe_finset] using hcard)
theorem mkQ_simpleTensorMatrix_eq_zero_of_ncard_eq_ge (hchar2 : ringChar k ≠ 2) {n : ℕ} (hn : 3 ≤ n)
    (ω : V) (M : ∀ i j : Fin n, i < j → V)
    (hncard : n ≤ {p : sym2LT n | M p.1.1 p.1.2 p.2 = ω}.ncard) :
    mkQ k V n (simpleTensorMatrix (k := k) M) = 0 := by
  rw [simpleTensorMatrix_def]; exact mkQ_tprod_eq_zero_of_ncard_eq_ge hchar2 hn ω _ hncard
theorem mkQ_simpleTensorMatrix_eq_zero_of_card_eq_ge (hchar2 : ringChar k ≠ 2) {n : ℕ} (hn : 3 ≤ n)
    (ω : V) (M : ∀ i j : Fin n, i < j → V) [DecidablePred fun p : sym2LT n ↦ M p.1.1 p.1.2 p.2 = ω]
    (hcard : n ≤ #{p : sym2LT n | M p.1.1 p.1.2 p.2 = ω}) :
    mkQ k V n (simpleTensorMatrix (k := k) M) = 0 := by
  rw [simpleTensorMatrix_def]; exact mkQ_tprod_eq_zero_of_card_eq_ge hchar2 hn ω _ hcard
theorem subsingleton_of_two_mul_finrank_lt (hchar2 : ringChar k ≠ 2) [FiniteDimensional k V] {n : ℕ}
    (hd : 1 ≤ Module.finrank k V) (hn : 2 * Module.finrank k V < n) :
    Subsingleton (LambdaS2 k V n) := by
  let d := Module.finrank k V; let b : Module.Basis (Fin d) k V := Module.finBasis k V
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hgen_zero (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) : partitionGen b P = 0 := by
    refine partitionGen_eq_zero_of_not_isCycleFree_of_ringChar_ne_two hchar2 b fun hcf ↦ ?_
    rw [EdgePartition.isCycleFree_iff] at hcf
    have hsum : ∑ i : Fin d, (P.comp i).edgeSet.ncard = n * (n - 1) / 2 := by
      rw [P.sum_ncard_edgeSet_comp, ← coe_edgeFinset, Set.ncard_coe_finset,
        card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
    have htot : n * (n - 1) / 2 ≤ d * (n - 1) := by
      rw [← hsum, ← show ∑ _i : Fin d, (n - 1) = d * (n - 1) by simp]
      exact Finset.sum_le_sum fun i _ ↦ by
        have := (hcf i).ncard_edgeSet_add_one_le_card
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this; omega
    have heven : 2 ∣ n * (n - 1) := by
      rcases n with _ | m; · simp
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      exacts [⟨(2 * r + 1) * r, by simp; ring⟩, ⟨(r + 1) * (2 * r + 1), by simp; ring⟩]
    have hmul : n * (n - 1) ≤ 2 * d * (n - 1) := by
      have := Nat.mul_le_mul_left 2 htot
      rwa [Nat.mul_div_cancel' heven, ← Nat.mul_assoc] at this
    exact absurd (Nat.le_of_mul_le_mul_right hmul (by omega)) (by omega)
  have htop : (⊤ : Submodule k (LambdaS2 k V n)) = ⊥ := by
    rw [← span_range_partitionGen b n, Submodule.span_eq_bot]; rintro _ ⟨P, rfl⟩; exact hgen_zero P
  exact ⟨fun x y ↦ ((Submodule.mem_bot (R := k)).mp (htop ▸ Submodule.mem_top)).trans
    ((Submodule.mem_bot (R := k)).mp (htop ▸ Submodule.mem_top)).symm⟩
theorem finrank_eq_zero_of_two_mul_finrank_lt (hchar2 : ringChar k ≠ 2) [FiniteDimensional k V]
    {n : ℕ} (hd : 1 ≤ Module.finrank k V) (hn : 2 * Module.finrank k V < n) :
    Module.finrank k (LambdaS2 k V n) = 0 :=
  let _ := subsingleton_of_two_mul_finrank_lt (V := V) hchar2 hd hn
  Module.finrank_zero_of_subsingleton
end RepeatedEntriesAndHighDegree
end LambdaS2

end Papers.arxiv_2102_09422
