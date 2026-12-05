module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hothem, "Extending higher Bruhat
   orders to non-longest words in $S_n$", arXiv:2105.15181, https://arxiv.org/abs/2105.15181.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.AffineWeyl.Action
public import PaperLib.GroupTheory.AffineWeyl.Cartan
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Data.Finset.Sort

/-!
# Periodic Permutations and Affine Type A Presentation (`arXiv:2105.15181v1`)

Formalization of the first part of Section 6.2 of Daniel Hothem's *Extending Higher Bruhat
Orders to non-longest words in $S_n$* (`arXiv:2105.15181v1`):

- `intKSubsets`, `tuplePermSetoid`, `intKSubsetsEquivQuotTuple`: $C(\mathbb{Z}, k)$ and
  $S_k$-orbits of injective $k$-tuples.
- `periodicPermSubgroup`, `PeriodicPerm`, `shiftPerm`, `affSimpleFun`, `mod_succ_ne_mod`,
  `affSimplePerm`: $N$-periodic permutations $\Sigma_N$, fundamental translation, and periodic
  adjacent transpositions.
- `affineWeylGroupAToPeriodicPerm`, `AffineWeylGroupA1`, `affineWeylGroupA1ToPeriodicPerm`,
  `affSimplePerm_two_prod_zpow`: Coxeter homomorphisms $W^{\mathrm{aff}}_{N-1} \to \Sigma_N$
  ($N \ge 3$) and $W^{\mathrm{aff}}_1 \to \Sigma_2$.
- `periodicWindowSum`, `periodicDisp`, `periodicPermZeroSumSubgroup`, `PeriodicPermZeroSum`,
  `shiftConjAut`, `periodicPermEquivSemidirect`: window displacement sum, zero-displacement
  subgroup $\Sigma_{N, 0}$, and semidirect product
  $\Sigma_N \cong \Sigma_{N, 0} \rtimes \mathbb{Z}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_15181

/-! ### Section 1: Size-$k$ Subsets of $\mathbb{Z}$ and $S_k$-Orbits -/

/-- Size-$k$ finite subsets of $\mathbb{Z}$. -/
abbrev intKSubsets (k : ℕ) : Type := { S : Finset ℤ // S.card = k }
theorem intKSubsets_def (k : ℕ) : intKSubsets k = { S : Finset ℤ // S.card = k } := rfl
@[ext] theorem intKSubsets_ext {k : ℕ} {S T : intKSubsets k} (h : S.1 = T.1) : S = T :=
  Subtype.ext h

/-- Orbit equivalence on injective $k$-tuples `Fin k ↪ ℤ` under the right action of $S_k$. -/
@[expose] def tuplePermSetoid (k : ℕ) : Setoid (Fin k ↪ ℤ) where
  r f g := ∃ σ : Equiv.Perm (Fin k), ∀ i, g i = f (σ i)
  iseqv :=
    { refl := fun _ ↦ ⟨1, fun _ ↦ rfl⟩
      symm := fun ⟨σ, h⟩ ↦ ⟨σ⁻¹, fun i ↦ by rw [h (σ⁻¹ i)]; simp⟩
      trans := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₁ * σ₂, fun i ↦ by rw [h₂ i, h₁ (σ₂ i)]; rfl⟩ }
theorem tuplePermSetoid_def (k : ℕ) :
    (tuplePermSetoid k).r = fun f g ↦ ∃ σ : Equiv.Perm (Fin k), ∀ i, g i = f (σ i) := rfl
@[simp] theorem tuplePermSetoid_iff {k : ℕ} {f g : Fin k ↪ ℤ} :
    (tuplePermSetoid k).r f g ↔ ∃ σ : Equiv.Perm (Fin k), ∀ i, g i = f (σ i) := Iff.rfl

private lemma tuplePerm_rel_iff_image_eq {k : ℕ} (f g : Fin k ↪ ℤ) :
    (tuplePermSetoid k).r f g ↔ Finset.univ.image f = Finset.univ.image g := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ by ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact
    ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, by simp [hσ, hi]⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by rw [← hσ i, hi]⟩⟩,
    fun himg ↦ by
      have h1 (i : Fin k) : ∃ j, f j = g i := by
        simpa [← himg] using Finset.mem_image_of_mem g (Finset.mem_univ i)
      have h2 (j : Fin k) : ∃ i, g i = f j := by
        simpa [himg] using Finset.mem_image_of_mem f (Finset.mem_univ j)
      choose σ hσ using h1; choose τ hτ using h2
      exact ⟨⟨σ, τ, fun i ↦ g.injective (by rw [hτ, hσ]), fun j ↦ f.injective (by rw [hσ, hτ])⟩,
        fun i ↦ (hσ i).symm⟩⟩

private lemma sortedEmb_image {k : ℕ} (S : intKSubsets k) : Finset.univ.image
    ((S.1.orderIsoOfFin S.2).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)) = S.1 := by
  ext z; simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv, Function.Embedding.coe_subtype, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (S.1.orderIsoOfFin S.2 i).2,
    fun hz ↦ ⟨(S.1.orderIsoOfFin S.2).symm ⟨z, hz⟩, by simp⟩⟩

/-- Identification of $C(\mathbb{Z}, k)$ with $S_k$-orbits of injective $k$-tuples `Fin k ↪ ℤ`. -/
noncomputable def intKSubsetsEquivQuotTuple (k : ℕ) :
    intKSubsets k ≃ Quotient (tuplePermSetoid k) where
  toFun S := Quotient.mk (tuplePermSetoid k)
    ((S.1.orderIsoOfFin S.2).toEquiv.toEmbedding.trans (Function.Embedding.subtype _))
  invFun := Quotient.lift (fun f ↦ ⟨Finset.univ.image f, by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]⟩)
    fun f g h ↦ Subtype.ext ((tuplePerm_rel_iff_image_eq f g).mp h)
  left_inv S := Subtype.ext (sortedEmb_image S)
  right_inv q := by induction q using Quotient.inductionOn with
    | h f => exact Quotient.sound ((tuplePerm_rel_iff_image_eq _ _).mpr (sortedEmb_image _))
@[simp] theorem intKSubsetsEquivQuotTuple_apply (k : ℕ) (S : intKSubsets k) :
    intKSubsetsEquivQuotTuple k S = Quotient.mk (tuplePermSetoid k)
      ((S.1.orderIsoOfFin S.2).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)) := by rfl
@[simp] theorem intKSubsetsEquivQuotTuple_symm_mk_coe {k : ℕ} (f : Fin k ↪ ℤ) :
    ((intKSubsetsEquivQuotTuple k).symm (Quotient.mk (tuplePermSetoid k) f)).1 =
      Finset.univ.image f := by rfl

/-! ### Section 2: Periodic Permutations, Affine Weyl Group, and Semidirect Product -/

/-- The subgroup of $N$-periodic permutations of $\mathbb{Z}$. -/
@[expose] def periodicPermSubgroup (N : ℕ) : Subgroup (Equiv.Perm ℤ) where
  carrier := { w | ∀ i : ℤ, w (i + N) = w i + N }
  one_mem' _ := rfl
  mul_mem' hu hv i := by simp only [Equiv.Perm.coe_mul, Function.comp_apply]; rw [hv, hu]
  inv_mem' {w} hw i := w.injective (by change w (w⁻¹ (i + N)) = w (w⁻¹ i + N); rw [hw]; simp)
/-- The group $\Sigma_N$ of $N$-periodic permutations of $\mathbb{Z}$. -/
abbrev PeriodicPerm (N : ℕ) : Type := periodicPermSubgroup N
@[simp] theorem mem_periodicPermSubgroup_iff {N : ℕ} {w : Equiv.Perm ℤ} :
    w ∈ periodicPermSubgroup N ↔ ∀ i : ℤ, w (i + N) = w i + N := Iff.rfl
theorem periodicPerm_sub {N : ℕ} (w : PeriodicPerm N) (i : ℤ) : w.1 (i - N) = w.1 i - N := by
  have h := w.2 (i - N); rw [sub_add_cancel] at h; linarith
theorem periodicPerm_add_mul {N : ℕ} (w : PeriodicPerm N) (i c : ℤ) :
    w.1 (i + c * N) = w.1 i + c * N := by
  induction c using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show i + (k + 1) * (N : ℤ) = (i + k * N) + N by ring, w.2, ih]; ring
  | pred k ih =>
    rw [show i + (-k - 1) * (N : ℤ) = (i + (-k) * N) - N by ring, periodicPerm_sub, ih]; ring
@[ext] theorem periodicPerm_ext {N : ℕ} {u v : PeriodicPerm N} (h : ∀ i : ℤ, u.1 i = v.1 i) :
    u = v := Subtype.ext (Equiv.Perm.ext h)
@[simp] theorem periodicPerm_one_apply {N : ℕ} (i : ℤ) : ((1 : PeriodicPerm N).1) i = i := rfl
@[simp] theorem periodicPerm_mul_apply {N : ℕ} (u v : PeriodicPerm N) (i : ℤ) :
    ((u * v).1) i = u.1 (v.1 i) := rfl
@[simp] theorem periodicPerm_inv_apply {N : ℕ} (w : PeriodicPerm N) (i : ℤ) :
    ((w⁻¹).1) i = w.1.symm i := rfl

/-- The fundamental translation permutation `i ↦ i + 1` in $\Sigma_N$. -/
@[expose] def shiftPerm (N : ℕ) : PeriodicPerm N :=
  ⟨⟨(· + 1), (· - 1), fun i ↦ by ring, fun i ↦ by ring⟩, fun i ↦ add_right_comm i N 1⟩
@[simp] theorem shiftPerm_apply (N : ℕ) (i : ℤ) : (shiftPerm N).1 i = i + 1 := rfl
@[simp] theorem shiftPerm_symm_apply (N : ℕ) (i : ℤ) : (shiftPerm N).1.symm i = i - 1 := rfl
theorem shiftPerm_inv_apply (N : ℕ) (i : ℤ) : ((shiftPerm N)⁻¹).1 i = i - 1 := rfl
theorem shiftPerm_zpow_apply (N : ℕ) (d i : ℤ) : ((shiftPerm N ^ d).1) i = i + d := by
  induction d using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, periodicPerm_mul_apply, shiftPerm_apply, ih]
    ring
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = (-1) + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
      periodicPerm_mul_apply, shiftPerm_inv_apply, ih]
    ring
theorem shiftPerm_zpow_injective (N : ℕ) : Function.Injective fun d : ℤ ↦ shiftPerm N ^ d :=
  fun _ _ h ↦ by
    have hv := congrArg (fun w : PeriodicPerm N ↦ w.1 0) h
    rw [shiftPerm_zpow_apply, shiftPerm_zpow_apply] at hv
    linarith

/-- Underlying map on $\mathbb{Z}$ swapping `k * N + i` and `k * N + i + 1` for $N \ge 2$. -/
@[expose] def affSimpleFun (N : ℕ) (i x : ℤ) : ℤ :=
  if 2 ≤ N then if x % (N : ℤ) = i % (N : ℤ) then x + 1
    else if x % (N : ℤ) = (i + 1) % (N : ℤ) then x - 1 else x else x
theorem affSimpleFun_def (N : ℕ) (i x : ℤ) : affSimpleFun N i x =
    if 2 ≤ N then if x % (N : ℤ) = i % (N : ℤ) then x + 1
      else if x % (N : ℤ) = (i + 1) % (N : ℤ) then x - 1 else x else x := rfl
private lemma mod_add_ne {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) (a : ℤ) :
    (a + k) % (N : ℤ) ≠ a % (N : ℤ) := fun h ↦ by
  have := Int.le_of_dvd (by omega : (0 : ℤ) < k)
    (by simpa [add_sub_cancel_left] using Int.ModEq.dvd h); omega
/-- For $N \ge 2$, consecutive integers have distinct residues modulo $N$. -/
theorem mod_succ_ne_mod {N : ℕ} (hN : 2 ≤ N) (i : ℤ) : (i + 1) % (N : ℤ) ≠ i % (N : ℤ) :=
  mod_add_ne zero_lt_one hN i
private lemma modEq_add_one_iff {N : ℕ} {a b : ℤ} :
    (a + 1) % (N : ℤ) = (b + 1) % (N : ℤ) ↔ a % (N : ℤ) = b % (N : ℤ) :=
  ⟨fun h ↦ by simpa [Int.ModEq] using Int.ModEq.sub_right 1 h,
   fun h ↦ by simpa [Int.ModEq] using Int.ModEq.add_right 1 h⟩
private lemma modEq_sub_one_iff {N : ℕ} {a b : ℤ} :
    (a - 1) % (N : ℤ) = b % (N : ℤ) ↔ a % (N : ℤ) = (b + 1) % (N : ℤ) :=
  ⟨fun h ↦ by simpa [Int.ModEq] using Int.ModEq.add_right 1 h,
   fun h ↦ by simpa [Int.ModEq] using Int.ModEq.sub_right 1 h⟩
/-- When `x ≡ i [ZMOD N]` and $N \ge 2$, `affSimpleFun N i x = x + 1`. -/
theorem affSimpleFun_eq_add_one {N : ℕ} (hN : 2 ≤ N) (i x : ℤ)
    (h : x % (N : ℤ) = i % (N : ℤ)) : affSimpleFun N i x = x + 1 := by
  simp [affSimpleFun_def, hN, h]
/-- When `x ≡ i + 1 [ZMOD N]` and $N \ge 2$, `affSimpleFun N i x = x - 1`. -/
theorem affSimpleFun_eq_sub_one {N : ℕ} (hN : 2 ≤ N) (i x : ℤ)
    (h : x % (N : ℤ) = (i + 1) % (N : ℤ)) : affSimpleFun N i x = x - 1 := by
  simp [affSimpleFun_def, hN, h, mod_succ_ne_mod hN i]
/-- When `x` is congruent modulo $N$ to neither `i` nor `i + 1`, `affSimpleFun N i x = x`. -/
theorem affSimpleFun_eq_self {N : ℕ} (hN : 2 ≤ N) (i x : ℤ)
    (h1 : x % (N : ℤ) ≠ i % (N : ℤ)) (h2 : x % (N : ℤ) ≠ (i + 1) % (N : ℤ)) :
    affSimpleFun N i x = x := by simp [affSimpleFun_def, hN, h1, h2]
/-- `affSimpleFun N i` is involutive on $\mathbb{Z}$. -/
theorem affSimpleFun_involutive (N : ℕ) (i : ℤ) :
    Function.Involutive (affSimpleFun N i) := fun x ↦ by
  by_cases hN : 2 ≤ N
  · by_cases h1 : x % (N : ℤ) = i % (N : ℤ)
    · rw [affSimpleFun_eq_add_one hN i x h1,
        affSimpleFun_eq_sub_one hN i (x + 1) (modEq_add_one_iff.mpr h1)]
      ring
    · by_cases h2 : x % (N : ℤ) = (i + 1) % (N : ℤ)
      · rw [affSimpleFun_eq_sub_one hN i x h2,
          affSimpleFun_eq_add_one hN i (x - 1) (modEq_sub_one_iff.mpr h2)]
        ring
      · rw [affSimpleFun_eq_self hN i x h1 h2, affSimpleFun_eq_self hN i x h1 h2]
  · simp [affSimpleFun_def, hN]
private lemma affSimpleFun_periodic (N : ℕ) (i x : ℤ) :
    affSimpleFun N i (x + N) = affSimpleFun N i x + N := by
  by_cases hN : 2 ≤ N
  · simp only [affSimpleFun_def, hN, ↓reduceIte, Int.add_emod_right]; split_ifs <;> ring
  · simp [affSimpleFun_def, hN]

/-- Canonical $N$-periodic adjacent transposition swapping `k * N + i` and `k * N + i + 1`
for all `k : ℤ` (for $N \ge 2$). -/
def affSimplePerm (N : ℕ) (i : ℤ) : PeriodicPerm N :=
  ⟨Function.Involutive.toPerm (affSimpleFun N i) (affSimpleFun_involutive N i),
    affSimpleFun_periodic N i⟩
@[simp] theorem affSimplePerm_apply (N : ℕ) (i x : ℤ) :
    (affSimplePerm N i).1 x = affSimpleFun N i x := by rfl
@[simp] theorem affSimplePerm_sq (N : ℕ) (i : ℤ) : affSimplePerm N i ^ 2 = 1 := by
  rw [sq]; ext x; simp [affSimpleFun_involutive N i x]
@[simp] theorem affSimplePerm_mul_self (N : ℕ) (i : ℤ) :
    affSimplePerm N i * affSimplePerm N i = 1 := by rw [← sq, affSimplePerm_sq]
@[simp] theorem affSimplePerm_inv (N : ℕ) (i : ℤ) : (affSimplePerm N i)⁻¹ = affSimplePerm N i :=
  inv_eq_of_mul_eq_one_right (affSimplePerm_mul_self N i)
private lemma affSimplePerm_eq_of_emod_eq {N : ℕ} {i j : ℤ} (h : i % (N : ℤ) = j % (N : ℤ)) :
    affSimplePerm N i = affSimplePerm N j := by
  have h1 := modEq_add_one_iff.mpr h
  ext x; simp only [affSimplePerm_apply, affSimpleFun_def, h, h1]
theorem affSimplePerm_add_mul (N : ℕ) (i c : ℤ) :
    affSimplePerm N (i + c * N) = affSimplePerm N i :=
  affSimplePerm_eq_of_emod_eq (Int.add_mul_emod_self_right _ _ _)
theorem shiftPerm_conj_affSimplePerm (N : ℕ) (i : ℤ) :
    shiftPerm N * affSimplePerm N i * (shiftPerm N)⁻¹ = affSimplePerm N (i + 1) := by
  ext x; simp only [periodicPerm_mul_apply, shiftPerm_apply, shiftPerm_inv_apply,
    affSimplePerm_apply, affSimpleFun_def]
  by_cases hN : 2 ≤ N
  · simp only [hN, ↓reduceIte, modEq_sub_one_iff]; split_ifs <;> ring
  · simp [hN]

private lemma affSimplePerm_comm_int {N : ℕ} {i j : ℤ} (h0 : i % (N : ℤ) ≠ j % (N : ℤ))
    (h1 : (i + 1) % (N : ℤ) ≠ j % (N : ℤ)) (h2 : i % (N : ℤ) ≠ (j + 1) % (N : ℤ)) (hN : 3 ≤ N) :
    affSimplePerm N i * affSimplePerm N j = affSimplePerm N j * affSimplePerm N i := by
  have hN2 : 2 ≤ N := by omega
  have h3 : (i + 1) % (N : ℤ) ≠ (j + 1) % (N : ℤ) := fun h ↦ h0 (modEq_add_one_iff.mp h)
  have aux {a b x : ℤ} (q0 : a % (N : ℤ) ≠ b % N) (q1 : (a + 1) % N ≠ b % N)
      (q2 : a % N ≠ (b + 1) % N) (q3 : (a + 1) % N ≠ (b + 1) % N)
      (hx : x % N = a % N ∨ x % N = (a + 1) % N) :
      affSimpleFun N b (affSimpleFun N a x) = affSimpleFun N a (affSimpleFun N b x) := by
    rcases hx with hxa | hxa1
    · rw [affSimpleFun_eq_self hN2 b x (hxa ▸ q0) (hxa ▸ q2), affSimpleFun_eq_add_one hN2 a x hxa,
        affSimpleFun_eq_self hN2 b _ ((modEq_add_one_iff.mpr hxa) ▸ q1)
          ((modEq_add_one_iff.mpr hxa) ▸ q3)]
    · have hs := modEq_sub_one_iff.mpr hxa1
      rw [affSimpleFun_eq_self hN2 b x (hxa1 ▸ q1) (hxa1 ▸ q3),
        affSimpleFun_eq_sub_one hN2 a x hxa1,
        affSimpleFun_eq_self hN2 b _ (hs ▸ q0) (hs ▸ q2)]
  ext x; simp only [periodicPerm_mul_apply, affSimplePerm_apply]
  by_cases hxi : x % (N : ℤ) = i % N ∨ x % N = (i + 1) % N
  · exact (aux h0 h1 h2 h3 hxi).symm
  · by_cases hxj : x % (N : ℤ) = j % N ∨ x % N = (j + 1) % N
    · exact aux h0.symm h2.symm h1.symm h3.symm hxj
    · push Not at hxi hxj
      simp only [affSimpleFun_eq_self hN2 i x hxi.1 hxi.2,
        affSimpleFun_eq_self hN2 j x hxj.1 hxj.2]

private lemma affSimplePerm_braid_next_int {N : ℕ} (hN : 3 ≤ N) (i : ℤ) :
    affSimplePerm N i * affSimplePerm N (i + 1) * affSimplePerm N i =
      affSimplePerm N (i + 1) * affSimplePerm N i * affSimplePerm N (i + 1) := by
  have hN2 : 2 ≤ N := by omega
  have hab : i % (N : ℤ) ≠ (i + 1) % (N : ℤ) := (mod_succ_ne_mod hN2 i).symm
  have hbc : (i + 1) % (N : ℤ) ≠ (i + 1 + 1) % (N : ℤ) := (mod_succ_ne_mod hN2 (i + 1)).symm
  have hac : i % (N : ℤ) ≠ (i + 1 + 1) % (N : ℤ) := by
    simpa [add_assoc] using (mod_add_ne (by omega : 0 < 2) hN i).symm
  ext x; simp only [periodicPerm_mul_apply, affSimplePerm_apply]
  by_cases ha : x % (N : ℤ) = i % (N : ℤ)
  · have ha1 := modEq_add_one_iff.mpr ha; have ha2 := modEq_add_one_iff.mpr ha1
    rw [affSimpleFun_eq_add_one hN2 i x ha, affSimpleFun_eq_add_one hN2 (i + 1) (x + 1) ha1,
      affSimpleFun_eq_self hN2 i (x + 1 + 1) (ha2.symm ▸ hac.symm) (ha2.symm ▸ hbc.symm),
      affSimpleFun_eq_self hN2 (i + 1) x (ha ▸ hab) (ha ▸ hac),
      affSimpleFun_eq_add_one hN2 i x ha, affSimpleFun_eq_add_one hN2 (i + 1) (x + 1) ha1]
  · by_cases hb : x % (N : ℤ) = (i + 1) % (N : ℤ)
    · have hs := modEq_sub_one_iff.mpr hb; have hb1 := modEq_add_one_iff.mpr hb
      rw [affSimpleFun_eq_sub_one hN2 i x hb,
        affSimpleFun_eq_self hN2 (i + 1) (x - 1) (hs ▸ hab) (hs ▸ hac),
        affSimpleFun_eq_add_one hN2 i (x - 1) hs, affSimpleFun_eq_add_one hN2 (i + 1) x hb,
        affSimpleFun_eq_self hN2 i (x + 1) (hb1.symm ▸ hac.symm) (hb1.symm ▸ hbc.symm),
        affSimpleFun_eq_sub_one hN2 (i + 1) (x + 1) hb1]; ring
    · by_cases hc : x % (N : ℤ) = (i + 1 + 1) % (N : ℤ)
      · have hs := modEq_sub_one_iff.mpr hc; have hs2 := modEq_sub_one_iff.mpr hs
        rw [affSimpleFun_eq_self hN2 i x ha hb, affSimpleFun_eq_sub_one hN2 (i + 1) x hc,
          affSimpleFun_eq_sub_one hN2 i (x - 1) hs,
          affSimpleFun_eq_self hN2 (i + 1) (x - 1 - 1) (hs2 ▸ hab) (hs2 ▸ hac)]
      · simp only [affSimpleFun_eq_self hN2 i x ha hb, affSimpleFun_eq_self hN2 (i + 1) x hb hc]

private lemma cycNext_val_mod {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1 + 1)) :
    ((AffineWeyl.cycNext (N - 1) i).val : ℤ) % (N : ℤ) = ((i.val : ℤ) + 1) % (N : ℤ) := by
  rw [AffineWeyl.val_cycNext, Int.natCast_emod, Nat.cast_add, Nat.cast_one,
    show ((N - 1 + 1 : ℕ) : ℤ) = N by omega, Int.emod_emod]

/-- Distant generators in `affSimplePerm N` commute for $N \ge 3$. -/
theorem affSimplePerm_comm {N : ℕ} (hN : 3 ≤ N) {i j : Fin (N - 1 + 1)} (hne : j ≠ i)
    (hnext : j ≠ AffineWeyl.cycNext (N - 1) i) (hprev : j ≠ AffineWeyl.cycPrev (N - 1) i) :
    affSimplePerm N i.val * affSimplePerm N j.val =
      affSimplePerm N j.val * affSimplePerm N i.val := by
  have hm {a b : ℕ} (ha : a < N - 1 + 1) (hb : b < N - 1 + 1) (h : (a : ℤ) % N = (b : ℤ) % N) :
      a = b := by
    rw [Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega
  refine affSimplePerm_comm_int (fun h ↦ hne (Fin.ext (hm i.isLt j.isLt h).symm))
    (fun h ↦ hnext (Fin.ext (by
      rw [← cycNext_val_mod (by omega) i] at h
      exact (hm (AffineWeyl.cycNext (N - 1) i).isLt j.isLt h).symm)))
    (fun h ↦ hprev (by
      rw [← cycNext_val_mod (by omega) j] at h
      rw [Fin.ext (hm i.isLt (AffineWeyl.cycNext (N - 1) j).isLt h),
        AffineWeyl.cycPrev_cycNext])) hN

/-- Adjacent generators in `affSimplePerm N` satisfy the braid relation for $N \ge 3$. -/
theorem affSimplePerm_braid {N : ℕ} (hN : 3 ≤ N) {i j : Fin (N - 1 + 1)}
    (hadj : j = AffineWeyl.cycNext (N - 1) i ∨ j = AffineWeyl.cycPrev (N - 1) i) :
    affSimplePerm N i.val * affSimplePerm N j.val * affSimplePerm N i.val =
      affSimplePerm N j.val * affSimplePerm N i.val * affSimplePerm N j.val := by
  have hadd (a : Fin (N - 1 + 1)) : affSimplePerm N ((AffineWeyl.cycNext (N - 1) a).val : ℤ) =
      affSimplePerm N ((a.val : ℤ) + 1) :=
    affSimplePerm_eq_of_emod_eq (cycNext_val_mod (by omega) a)
  rcases hadj with rfl | rfl
  · rw [hadd]; exact affSimplePerm_braid_next_int hN i.val
  · have h := (affSimplePerm_braid_next_int hN (AffineWeyl.cycPrev (N - 1) i).val).symm
    rwa [← hadd _, AffineWeyl.cycNext_cycPrev] at h

/-- Canonical Coxeter homomorphism from $W^{\mathrm{aff}}_{N-1}$ to $\Sigma_N$ for $N \ge 3$. -/
def affineWeylGroupAToPeriodicPerm (N : ℕ) (hN : 3 ≤ N) :
    AffineWeyl.AffineWeylGroupA (N - 1) →* PeriodicPerm N :=
  PresentedGroup.toGroup (f := fun i : Fin (N - 1 + 1) ↦ affSimplePerm N i.val) fun r hr ↦ by
    rw [AffineWeyl.affineWeylRelsA_def] at hr
    rcases hr with ⟨i, rfl⟩ | ⟨i, j, hadj, rfl⟩ | ⟨i, j, hsep, rfl⟩
    · simp [affSimplePerm_sq]
    · let a := affSimplePerm N i.val
      let b := affSimplePerm N j.val
      have hbr : a * b * a = b * a * b := affSimplePerm_braid hN hadj
      have hcalc : (a * b) ^ 3 = 1 := by
        calc (a * b) ^ 3
          _ = (a * b * a) * (b * a * b) := by
            rw [pow_succ, pow_succ, pow_one]
            group
          _ = a * (b * ((a * a) * (b * a))) := by
            rw [← hbr]
            group
          _ = (a * (b * b)) * a := by
            rw [affSimplePerm_mul_self, one_mul]
            group
          _ = 1 := by rw [affSimplePerm_mul_self, mul_one, affSimplePerm_mul_self]
      simpa [a, b] using hcalc
    · let a := affSimplePerm N i.val
      let b := affSimplePerm N j.val
      have hc : a * b = b * a := affSimplePerm_comm hN hsep.1 hsep.2.1 hsep.2.2
      have hcalc : (a * b) ^ 2 = 1 := by
        calc (a * b) ^ 2
          _ = a * (b * a) * b := by
            rw [sq]
            group
          _ = (a * a) * (b * b) := by
            rw [← hc]
            group
          _ = 1 := by rw [affSimplePerm_mul_self, affSimplePerm_mul_self, one_mul]
      simpa [a, b] using hcalc
@[simp] theorem affineWeylGroupAToPeriodicPerm_genA (N : ℕ) (hN : 3 ≤ N) (i : Fin (N - 1 + 1)) :
    affineWeylGroupAToPeriodicPerm N hN (AffineWeyl.genA (N - 1) i) = affSimplePerm N i.val := by
  rw [AffineWeyl.genA_def]; exact PresentedGroup.toGroup.of _

/-- Coxeter relations of the rank-$2$ affine Weyl group $W^{\mathrm{aff}}_1$. -/
@[expose] def affineWeylRelsA1 : Set (FreeGroup (Fin 2)) :=
  { r | ∃ i : Fin 2, r = FreeGroup.of i ^ 2 }
theorem affineWeylRelsA1_def :
    affineWeylRelsA1 = { r | ∃ i : Fin 2, r = FreeGroup.of i ^ 2 } := rfl
/-- The Coxeter group $W^{\mathrm{aff}}_1 \cong D_\infty$. -/
abbrev AffineWeylGroupA1 : Type := PresentedGroup affineWeylRelsA1
/-- Canonical homomorphism from $W^{\mathrm{aff}}_1$ to $\Sigma_2$. -/
def affineWeylGroupA1ToPeriodicPerm : AffineWeylGroupA1 →* PeriodicPerm 2 :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ affSimplePerm 2 i.val) fun r ⟨_, h⟩ ↦ by
    subst h; simp [affSimplePerm_sq]
@[simp] theorem affineWeylGroupA1ToPeriodicPerm_of (i : Fin 2) :
    affineWeylGroupA1ToPeriodicPerm (PresentedGroup.of i) = affSimplePerm 2 i.val :=
  PresentedGroup.toGroup.of _

/-- In $\Sigma_2$, `s_1 * s_0` acts as a double-step translation on even integers. -/
theorem affSimplePerm_two_prod_zpow (m : ℤ) :
    ((affSimplePerm 2 1 * affSimplePerm 2 0) ^ m).1 0 = 2 * m := by
  let p := affSimplePerm 2 1 * affSimplePerm 2 0
  have hp2 (k : ℤ) : p.1 (2 * k) = 2 * k + 2 := by
    change affSimpleFun 2 1 (affSimpleFun 2 0 (2 * k)) = 2 * k + 2
    rw [affSimpleFun_eq_add_one (by decide) 0 (2 * k) (by omega),
      affSimpleFun_eq_add_one (by decide) 1 (2 * k + 1) (by omega)]; ring
  have hpi2 (k : ℤ) : (p⁻¹).1 (2 * k) = 2 * k - 2 := p.1.injective <| by
    rw [← periodicPerm_mul_apply, mul_inv_cancel, periodicPerm_one_apply]
    have h := hp2 (k - 1); ring_nf at h ⊢; exact h.symm
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, periodicPerm_mul_apply, ih, hp2]; ring
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = (-1) + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
      periodicPerm_mul_apply, ih, hpi2]; ring

/-- Window displacement sum $\sum_{i=0}^{N-1} (w(i) - i)$ of $w \in \Sigma_N$. -/
@[expose] def periodicWindowSum (N : ℕ) (w : PeriodicPerm N) : ℤ := ∑ i : Fin N, (w.1 i - i)
theorem periodicWindowSum_def (N : ℕ) (w : PeriodicPerm N) :
    periodicWindowSum N w = ∑ i : Fin N, (w.1 i - i) := rfl
private def modFin {N : ℕ} (hN : 1 ≤ N) (x : ℤ) : Fin N :=
  ⟨(x % (N : ℤ)).toNat, by
    have := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    omega⟩
private lemma modFin_val {N : ℕ} (hN : 1 ≤ N) (x : ℤ) : ((modFin hN x).val : ℤ) = x % (N : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0))
private noncomputable def modEquivOfPeriodicPerm {N : ℕ} (hN : 1 ≤ N) (w : PeriodicPerm N) :
    Fin N ≃ Fin N :=
  Equiv.ofBijective (fun i ↦ modFin hN (w.1 i.val))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
      have hv : w.1 i.val % (N : ℤ) = w.1 j.val % N := by
        rw [← modFin_val hN, ← modFin_val hN, congrArg Fin.val hij]
      obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.mp hv
      rw [mul_comm (N : ℤ) c, ← periodicPerm_add_mul w i.val c] at hc
      have heq := w.1.injective hc; have hc0 : c = 0 := by nlinarith [i.isLt, j.isLt]
      rw [hc0, zero_mul, add_zero] at heq; ext; omega, rfl⟩)
private lemma modEquiv_val {N : ℕ} (hN : 1 ≤ N) (w : PeriodicPerm N) (i : Fin N) :
    ((modEquivOfPeriodicPerm hN w i).val : ℤ) = w.1 i.val % (N : ℤ) := modFin_val hN _

theorem periodicPerm_dvd_windowSum {N : ℕ} (hN : 1 ≤ N) (w : PeriodicPerm N) :
    (N : ℤ) ∣ periodicWindowSum N w := by
  have hmod : ∑ i : Fin N, (w.1 i.val % (N : ℤ)) = ∑ i : Fin N, (i.val : ℤ) := by
    simp_rw [← modEquiv_val hN w]
    exact Equiv.sum_comp (modEquivOfPeriodicPerm hN w) (fun j : Fin N ↦ (j.val : ℤ))
  have hdiv (i : Fin N) : w.1 i.val - i.val = (N : ℤ) * (w.1 i.val / N) +
      (w.1 i.val % N - i.val) := by linarith [Int.mul_ediv_add_emod (w.1 i.val) N]
  rw [periodicWindowSum_def]; simp_rw [hdiv, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hmod, sub_self, add_zero, ← Finset.mul_sum]; exact dvd_mul_right _ _

theorem periodicWindowSum_mul {N : ℕ} (u v : PeriodicPerm N) :
    periodicWindowSum N (u * v) = periodicWindowSum N u + periodicWindowSum N v := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [periodicWindowSum_def]
  · have hsplit : periodicWindowSum N (u * v) =
        ∑ i : Fin N, (u.1 (v.1 i.val) - v.1 i.val) + periodicWindowSum N v := by
      rw [periodicWindowSum_def, periodicWindowSum_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [sub_add_sub_cancel]
    have hper (z : ℤ) : u.1 z - z = u.1 (z % N) - (z % N) := by
      have hq : z = z % N + (z / N) * N := by linarith [Int.mul_ediv_add_emod z N]
      conv_lhs => rw [hq, periodicPerm_add_mul]; ring_nf
    rw [hsplit]; simp_rw [hper (v.1 _), ← modEquiv_val hN v]
    rw [Equiv.sum_comp (modEquivOfPeriodicPerm hN v) (fun j : Fin N ↦ u.1 j.val - j.val)]; rfl
@[simp] theorem periodicWindowSum_one (N : ℕ) : periodicWindowSum N 1 = 0 := by
  simp [periodicWindowSum_def]
@[simp] theorem periodicWindowSum_inv {N : ℕ} (w : PeriodicPerm N) :
    periodicWindowSum N w⁻¹ = -periodicWindowSum N w := by
  have h := periodicWindowSum_mul w⁻¹ w; rw [inv_mul_cancel, periodicWindowSum_one] at h; linarith
@[simp] theorem periodicWindowSum_shiftPerm (N : ℕ) :
    periodicWindowSum N (shiftPerm N) = N := by simp [periodicWindowSum_def]
@[simp] theorem periodicWindowSum_affSimplePerm (N : ℕ) (i : ℤ) :
    periodicWindowSum N (affSimplePerm N i) = 0 := by
  by_cases hN : 2 ≤ N
  · let r0 := modFin (by omega : 1 ≤ N) i; let r1 := modFin (by omega : 1 ≤ N) (i + 1)
    have hr0 := modFin_val (by omega : 1 ≤ N) i; have hr1 := modFin_val (by omega : 1 ≤ N) (i + 1)
    have hne : r0.val ≠ r1.val := fun h ↦ mod_succ_ne_mod hN i (by rw [← hr1, ← hr0, h])
    have hterm (j : Fin N) : (affSimplePerm N i).1 j.val - j.val =
        (if j = r0 then (1 : ℤ) else 0) + (if j = r1 then (-1 : ℤ) else 0) := by
      have hj0 : (j.val : ℤ) % N = j.val :=
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr j.isLt)
      simp only [affSimplePerm_apply, affSimpleFun_def, hN, ↓reduceIte, hj0, ← hr0, ← hr1,
        Fin.ext_iff, Int.ofNat_inj]; split_ifs <;> omega
    simp only [periodicWindowSum_def, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  · simp [periodicWindowSum_def, affSimpleFun_def, hN]

/-- Total displacement homomorphism $\Sigma_N \to \mathbb{Z}$ for $N \ge 1$. -/
def periodicDisp (N : ℕ) (hN : 1 ≤ N) : PeriodicPerm N →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (periodicWindowSum N w / N)
  map_one' := by simp
  map_mul' u v := by
    obtain ⟨a, ha⟩ := periodicPerm_dvd_windowSum hN u
    obtain ⟨b, hb⟩ := periodicPerm_dvd_windowSum hN v; have hNz : (N : ℤ) ≠ 0 := by omega
    rw [periodicWindowSum_mul, ha, hb, ← mul_add, Int.mul_ediv_cancel_left _ hNz,
      Int.mul_ediv_cancel_left _ hNz, Int.mul_ediv_cancel_left _ hNz]; rfl
theorem periodicDisp_def (N : ℕ) (hN : 1 ≤ N) (w : PeriodicPerm N) :
    periodicDisp N hN w = Multiplicative.ofAdd (periodicWindowSum N w / N) := by rfl
@[simp] theorem periodicDisp_shiftPerm (N : ℕ) (hN : 1 ≤ N) :
    periodicDisp N hN (shiftPerm N) = Multiplicative.ofAdd 1 := by
  rw [periodicDisp_def, periodicWindowSum_shiftPerm, Int.ediv_self (by omega)]
@[simp] theorem periodicDisp_affSimplePerm (N : ℕ) (hN : 1 ≤ N) (i : ℤ) :
    periodicDisp N hN (affSimplePerm N i) = 1 := by
  rw [periodicDisp_def, periodicWindowSum_affSimplePerm, Int.zero_ediv]; rfl

/-- Normal subgroup of zero-displacement $N$-periodic permutations $\Sigma_{N, 0}$. -/
@[expose] def periodicPermZeroSumSubgroup (N : ℕ) : Subgroup (PeriodicPerm N) where
  carrier := { w | periodicWindowSum N w = 0 }
  one_mem' := periodicWindowSum_one N
  mul_mem' {u v} hu hv := by
    change periodicWindowSum N (u * v) = 0; rw [periodicWindowSum_mul, hu, hv]; rfl
  inv_mem' {w} hw := by
    change periodicWindowSum N w⁻¹ = 0; rw [periodicWindowSum_inv, hw, neg_zero]
/-- The zero-displacement subgroup of $\Sigma_N$. -/
abbrev PeriodicPermZeroSum (N : ℕ) : Type := periodicPermZeroSumSubgroup N
@[simp] theorem mem_periodicPermZeroSumSubgroup_iff {N : ℕ} {w : PeriodicPerm N} :
    w ∈ periodicPermZeroSumSubgroup N ↔ periodicWindowSum N w = 0 := Iff.rfl
theorem periodicPermZeroSumSubgroup_eq_ker (N : ℕ) (hN : 1 ≤ N) :
    periodicPermZeroSumSubgroup N = (periodicDisp N hN).ker := by
  ext w; simp only [mem_periodicPermZeroSumSubgroup_iff, MonoidHom.mem_ker, periodicDisp_def]
  refine ⟨fun hw ↦ by rw [hw, Int.zero_ediv]; rfl, fun hw ↦ ?_⟩
  obtain ⟨k, hk⟩ := periodicPerm_dvd_windowSum hN w
  have h1 := congrArg Multiplicative.toAdd hw
  rw [toAdd_ofAdd, hk, Int.mul_ediv_cancel_left _ (by omega)] at h1
  change k = 0 at h1; rw [hk, h1, mul_zero]
theorem affSimplePerm_mem_zeroSum (N : ℕ) (i : ℤ) :
    affSimplePerm N i ∈ periodicPermZeroSumSubgroup N := periodicWindowSum_affSimplePerm N i
theorem range_affineWeylGroupAToPeriodicPerm_le (N : ℕ) (hN : 3 ≤ N) :
    (affineWeylGroupAToPeriodicPerm N hN).range ≤ periodicPermZeroSumSubgroup N := by
  rintro w ⟨g, rfl⟩
  have hg : g ∈ Subgroup.closure (Set.range (AffineWeyl.genA (N - 1))) :=
    PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem _ hy => rcases hy with ⟨i, rfl⟩; simp
  | one => simp
  | mul _ _ _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  | inv _ _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha

/-- Conjugation action of $\mathbb{Z}$ (generated by `shiftPerm N`) on `PeriodicPermZeroSum N`. -/
def shiftConjAut (N : ℕ) : Multiplicative ℤ →* MulAut (PeriodicPermZeroSum N) where
  toFun d :=
    { toFun := fun w ↦ ⟨shiftPerm N ^ d.toAdd * w.1 * (shiftPerm N ^ d.toAdd)⁻¹, by
        rw [mem_periodicPermZeroSumSubgroup_iff, periodicWindowSum_mul,
          periodicWindowSum_mul, periodicWindowSum_inv]
        have hw : periodicWindowSum N w.1 = 0 := w.2
        rw [hw]; ring⟩
      invFun := fun w ↦ ⟨(shiftPerm N ^ d.toAdd)⁻¹ * w.1 * shiftPerm N ^ d.toAdd, by
        rw [mem_periodicPermZeroSumSubgroup_iff, periodicWindowSum_mul,
          periodicWindowSum_mul, periodicWindowSum_inv]
        have hw : periodicWindowSum N w.1 = 0 := w.2
        rw [hw]; ring⟩
      left_inv := fun _ ↦ Subtype.ext (by group)
      right_inv := fun _ ↦ Subtype.ext (by group)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp [Subgroup.coe_mul]) }
  map_one' := by ext w : 1; exact Subtype.ext (by simp)
  map_mul' _ _ := by ext w : 1; exact Subtype.ext (by
    simp only [MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_mul, zpow_add]; group)
@[simp] theorem shiftConjAut_apply_val (N : ℕ) (d : Multiplicative ℤ)
    (w : PeriodicPermZeroSum N) :
    (shiftConjAut N d w).1 = shiftPerm N ^ d.toAdd * w.1 * (shiftPerm N ^ d.toAdd)⁻¹ := by rfl
private lemma periodicWindowSum_shiftPerm_zpow (N : ℕ) (d : ℤ) :
    periodicWindowSum N (shiftPerm N ^ d) = d * N := by
  rw [periodicWindowSum_def]; simp_rw [shiftPerm_zpow_apply, add_sub_cancel_left]; simp; ring

/-- Semidirect product decomposition $\Sigma_N \cong \Sigma_{N,0} \rtimes \mathbb{Z}$
for $N \ge 1$. -/
def periodicPermEquivSemidirect (N : ℕ) (hN : 1 ≤ N) :
    PeriodicPerm N ≃* SemidirectProduct (PeriodicPermZeroSum N) (Multiplicative ℤ)
      (shiftConjAut N) :=
  MulEquiv.symm
    { toFun := fun p ↦ p.left.1 * shiftPerm N ^ p.right.toAdd
      invFun := fun w ↦
        ⟨⟨w * (shiftPerm N ^ (periodicDisp N hN w).toAdd)⁻¹, by
          rw [mem_periodicPermZeroSumSubgroup_iff, periodicWindowSum_mul, periodicWindowSum_inv]
          obtain ⟨k, hk⟩ := periodicPerm_dvd_windowSum hN w
          have hto : (periodicDisp N hN w).toAdd = k := by
            rw [periodicDisp_def, toAdd_ofAdd, hk, Int.mul_ediv_cancel_left _ (by omega)]
          rw [hto, periodicWindowSum_shiftPerm_zpow, hk]; ring⟩, periodicDisp N hN w⟩
      left_inv := fun ⟨w, d⟩ ↦ by
        have hd : periodicDisp N hN (w.1 * shiftPerm N ^ d.toAdd) = d := by
          have hwker : periodicDisp N hN w.1 = 1 :=
            MonoidHom.mem_ker.mp (periodicPermZeroSumSubgroup_eq_ker N hN ▸ w.2)
          rw [map_mul, hwker, one_mul, periodicDisp_def, periodicWindowSum_shiftPerm_zpow,
            Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr (by omega))]; rfl
        exact SemidirectProduct.ext (Subtype.ext (by dsimp only; rw [hd]; group)) hd
      right_inv := fun _ ↦ by dsimp only; group
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul,
          shiftConjAut_apply_val, toAdd_mul, zpow_add]; group }
@[simp] theorem periodicPermEquivSemidirect_symm_apply (N : ℕ) (hN : 1 ≤ N)
    (p : SemidirectProduct (PeriodicPermZeroSum N) (Multiplicative ℤ) (shiftConjAut N)) :
    (periodicPermEquivSemidirect N hN).symm p = p.left.1 * shiftPerm N ^ p.right.toAdd := by rfl

end Papers.arxiv_2105_15181
