module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.WalshSubmatrix
public import Papers.arxiv_2107_13809.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Equivalence between `MP_⋆^σ` and `MP^σ` via Walsh--Hadamard Matrices

This module formalizes Section 4 of Barsukov and Kanté (`arXiv:2107.13809`,
`mpartition_arxiv.tex:297-419`):

* Definition 4.2 (`mpartition_arxiv.tex:314`): real `n × n` Hadamard matrices (`Matrix.IsHadamard`);
* Lemma 4.3 (`lem:hadamard`, `mpartition_arxiv.tex:327`, Walsh 1923): existence and `2 ^ O(n)`
  deterministic multi-tape Turing machine constructibility of `2 ^ n × 2 ^ n` Hadamard matrices;
* Lemma 4.4 (`lem:monochrome`, `mpartition_arxiv.tex:335`, Alon 1986; Pudlák--Rödl--Savický 1988):
  disjoint submatrices `A × B` of size `|A| = |B| > √n` in an `n × n` Hadamard matrix are never
  monochromatic;
* the deterministic polynomial-time Hadamard blowup `starTo01` replacing each vertex `g ∈ G` by
  `2 ^ k` vertices (`2 ^ k > 4 |H|² + 1`) and resolving `⋆`-tuples using the first two block
  coordinates `(i₁, i₂)` (`mpartition_arxiv.tex:351-418`);
* Theorem 4.1 (`thm:mpstardichotomy`, `mpartition_arxiv.tex:301`): `MP^σ(H) ≡_P MP_⋆^σ(H)` and
  family polynomial-time equivalence of `MP^σ` and `MP_⋆^σ` for every finite signature `σ` whose
  relation symbols have arity at least `2` (including `MP` and `MP_⋆` on graphs), together with a
  verified counterexample (`mp_not_equiv_mpStar_unary_counterexample`) showing that for signatures
  containing a unary symbol (`arity = 1`), `MP^σ(H)` can be universal while `MP_⋆^σ(H)` is a proper
  subset even under the standing non-triviality condition of Observation 2.8.
-/

public section

namespace Papers.arxiv_2107_13809

open Function Matrix PaperLib PaperLib.Discrepancy.Walsh Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Hadamard Matrices, Walsh Constructibility, and Non-Monochromatic Submatrices -/

/-- **Definition 4.2 (`mpartition_arxiv.tex:314`)**: an `n × n` real matrix is a Hadamard matrix if
its entries lie in `{1, -1}` and `H * Hᵀ = n • I_n`, canonically represented by Mathlib's
`Matrix.IsHadamard`. -/
abbrev IsHadamardMatrix (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsHadamard

/-- Equivalence of `IsHadamardMatrix` with the exact formulation in Definition 4.2
(`mpartition_arxiv.tex:314-319`). -/
theorem isHadamardMatrix_iff (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    IsHadamardMatrix n M ↔
      (∀ i j : Fin n, M i j = 1 ∨ M i j = -1) ∧ M * M.transpose = (n : ℝ) • (1 : Matrix _ _ ℝ) := by
  refine ⟨fun h ↦ ⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mp (h.apply_mem i j),
      by simpa using h.mul_conjTranspose⟩,
    fun ⟨he, hm⟩ ↦ ⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (he i j),
      by simpa using hm, ?_⟩⟩
  by_cases hn0 : n = 0
  · subst hn0; ext i; exact Fin.elim0 i
  · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have h1 : M * ((n : ℝ)⁻¹ • M.transpose) = 1 := by
      rw [Matrix.mul_smul, hm, smul_smul, inv_mul_cancel₀ hnr, one_smul]
    have h2 : ((n : ℝ)⁻¹ • M.transpose) * M = 1 := mul_eq_one_comm.mp h1
    have h3 := congrArg ((n : ℝ) • ·) h2
    simpa [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hnr] using h3

/-- **Lemma 4.3 (`lem:hadamard`, `mpartition_arxiv.tex:327`, Walsh 1923)**: for every `n : ℕ` (in
particular every `n > 1`), `walshMatrix n` is a `2 ^ n × 2 ^ n` Hadamard matrix and there exist
constants `C, D : ℕ` such that the map `n ↦ walshTableBool (2 ^ n)` producing its complete
flattened `2 ^ n × 2 ^ n` sign table is computable on a deterministic multi-tape Turing machine in
time `O(C * 2 ^ (D * n) * (n + 1) ^ D)` (i.e. `2 ^ poly(n)`). -/
theorem lem_hadamard :
    (∀ n : ℕ, IsHadamardMatrix (2 ^ n) (walshMatrix n)) ∧
    (∃ C D : ℕ, ComputableInO (fun n : ℕ ↦ walshTableBool (2 ^ n)) encUnary encBits
      (fun n ↦ C * 2 ^ (D * n) * (n + 1) ^ D)
      (fun n ↦ C * 2 ^ (D * n) * (n + 1) ^ D)) :=
  ⟨isHadamard_walshMatrix, exists_computableInO_walshTableBool_two_pow⟩

/-- A submatrix `M[A, B]` indexed by `A, B ⊆ Fin n` is **monochromatic** if all entries on `A × B`
are equal (`mpartition_arxiv.tex:331-332`). -/
@[expose] def IsSubmatrixMonochromatic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (A B : Finset (Fin n)) : Prop :=
  ∃ v : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = v

/-- **Lemma 4.4 (`lem:monochrome`, `mpartition_arxiv.tex:335`, Alon 1986; Pudlák--Rödl--Savický
1988)**: for any `n × n` Hadamard matrix `M` and any two disjoint subsets `A, B ⊆ Fin n` with
`|A| = |B| > √n`, the submatrix `M[A, B]` is not monochromatic (it contains both `+1` and `-1`). -/
theorem lem_monochrome {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsHadamardMatrix n M)
    {A B : Finset (Fin n)} (hdisj : Disjoint A B) (hcard : A.card = B.card)
    (hgt : Real.sqrt (n : ℝ) < (A.card : ℝ)) :
    ¬ IsSubmatrixMonochromatic M A B ∧
      (∃ i ∈ A, ∃ j ∈ B, M i j = 1) ∧ (∃ i ∈ A, ∃ j ∈ B, M i j = -1) := by
  have hgt' : Real.sqrt (Fintype.card (Fin n) : ℝ) < (A.card : ℝ) := by simpa using hgt
  obtain ⟨⟨i₁, hi₁, j₁, hj₁, _, hpos⟩, ⟨i₂, hi₂, j₂, hj₂, _, hneg⟩⟩ :=
    exists_pos_and_neg_of_isHadamard_disjoint_sqrt_lt hM hdisj hcard hgt'
  refine ⟨?_, ⟨i₁, hi₁, j₁, hj₁, hpos⟩, ⟨i₂, hi₂, j₂, hj₂, hneg⟩⟩
  rintro ⟨v, hv⟩
  have h1 : (1 : ℝ) = v := hpos.symm.trans (hv i₁ hi₁ j₁ hj₁)
  have h2 : (-1 : ℝ) = v := hneg.symm.trans (hv i₂ hi₂ j₂ hj₂)
  linarith

/-! ### 2. Deterministic Polynomial-Time Hadamard Blowup `G ↦ G_{01}` -/

/-- Smallest positive exponent `k` with `4 * m ^ 2 + 1 < 2 ^ k` (`mpartition_arxiv.tex:351,399`). -/
@[expose] def hadamardExp (m : ℕ) : ℕ :=
  Nat.clog 2 (4 * m ^ 2 + 2)

/-- `hadamardExp m` satisfies `1 ≤ hadamardExp m` and `4 * m ^ 2 + 1 < 2 ^ hadamardExp m`. -/
theorem four_mul_sq_add_one_lt_two_pow_hadamardExp (m : ℕ) :
    4 * m ^ 2 + 1 < 2 ^ hadamardExp m := by
  have hle : 4 * m ^ 2 + 2 ≤ 2 ^ hadamardExp m :=
    Nat.le_pow_clog (by decide) (4 * m ^ 2 + 2)
  omega

/-- Resolve a `PosetStar` label to `Poset01` using Boolean Walsh entry `walshEntry i₁ i₂` when the
label is `.star` (`mpartition_arxiv.tex:355-359,403-406`). -/
@[expose] def resolveStarByWalsh (val : PosetStar) (i₁ i₂ : ℕ) : Poset01 :=
  match val with
  | .zero => .zero
  | .one => .one
  | .star => if walshEntry i₁ i₂ then .one else .zero

@[simp] theorem poset01EmbedStar_resolveStarByWalsh_le (val : PosetStar) (i₁ i₂ : ℕ) :
    poset01EmbedStar (resolveStarByWalsh val i₁ i₂) ≤ val := by
  cases val <;> simp only [resolveStarByWalsh]
  · rfl
  · rfl
  · split_ifs <;> decide

/-- Deterministic Hadamard blowup `G_{01}` (`mpartition_arxiv.tex:398-406`) of a finite
`(⋆, σ)`-structure `G` with block size `2 ^ k`: vertex `u < G.numVerts * 2 ^ k` represents
`v_{u / 2^k, u % 2^k}`, and `⋆`-tuples of arity `≥ 2` are replaced by `(W_k[i₁, i₂] + 1) / 2` on
their first two coordinates. -/
@[expose] def starTo01 (σ : FinSignature) (k : ℕ) (G : FinRelStruct σ PosetStar) :
    FinRelStruct σ Poset01 where
  numVerts := G.numVerts * 2 ^ k
  struct :=
    { interp := fun r t ↦
        let base : Fin (σ.arity r) → Fin G.numVerts := fun s ↦
          ⟨(t s).1 / 2 ^ k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (t s).2 (mul_comm _ _))⟩
        let i₁ := if h0 : 0 < σ.arity r then (t ⟨0, h0⟩).1 % 2 ^ k else 0
        let i₂ := if h1 : 1 < σ.arity r then (t ⟨1, h1⟩).1 % 2 ^ k else 0
        resolveStarByWalsh (G.struct.interp r base) i₁ i₂ }

/-- Canonical block-index encoding `(g, a) ↦ g * 2 ^ k + a` into `Fin (n * 2 ^ k)`. -/
@[expose] def blowupVertex {n : ℕ} (k : ℕ) (g : Fin n) (a : Fin (2 ^ k)) : Fin (n * 2 ^ k) :=
  ⟨g.1 * 2 ^ k + a.1, by
    calc g.1 * 2 ^ k + a.1 < g.1 * 2 ^ k + 2 ^ k := Nat.add_lt_add_left a.2 _
      _ = (g.1 + 1) * 2 ^ k := by ring
      _ ≤ n * 2 ^ k := Nat.mul_le_mul_right _ g.2⟩

@[simp] theorem blowupVertex_div {n : ℕ} (k : ℕ) (g : Fin n) (a : Fin (2 ^ k)) :
    (blowupVertex k g a).1 / 2 ^ k = g.1 := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  dsimp [blowupVertex]
  rw [mul_comm g.1 (2 ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt a.2, add_zero]

@[simp] theorem blowupVertex_mod {n : ℕ} (k : ℕ) (g : Fin n) (a : Fin (2 ^ k)) :
    (blowupVertex k g a).1 % 2 ^ k = a.1 := by
  dsimp [blowupVertex]
  rw [mul_comm g.1 (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]

/-- Canonical surjective projection homomorphism `π : G_{01} → G` (`mpartition_arxiv.tex:369`). -/
@[expose] def starTo01ProjHom (σ : FinSignature) (k : ℕ) (G : FinRelStruct σ PosetStar) :
    (lift01ToStar (starTo01 σ k G)).struct.Hom G.struct where
  toFun u := ⟨u.1 / 2 ^ k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq u.2 (mul_comm _ _))⟩
  map_rel' _ _ := poset01EmbedStar_resolveStarByWalsh_le _ _ _

/-- Surjectivity of `starTo01ProjHom` (`mpartition_arxiv.tex:369`). -/
theorem starTo01ProjHom_surjective (σ : FinSignature) (k : ℕ) (G : FinRelStruct σ PosetStar) :
    Surjective (starTo01ProjHom σ k G) := fun g ↦
  ⟨blowupVertex k g ⟨0, Nat.two_pow_pos k⟩, Fin.ext (blowupVertex_div k g _)⟩

/-- Exact homomorphism equivalence of the Hadamard blowup (`mpartition_arxiv.tex:370-418`): when
every symbol of `σ` has arity at least `2` and `k = hadamardExp H.numVerts`,
`starTo01 σ k G ∈ MP^σ(H) ↔ G ∈ MP_⋆^σ(H)` for every `(⋆, σ)`-structure `G`. -/
theorem starTo01_mem_mp_iff {σ : FinSignature} (har : ∀ r : Fin σ.numRels, 2 ≤ σ.arity r)
    (H G : FinRelStruct σ PosetStar) :
    starTo01 σ (hadamardExp H.numVerts) G ∈ MP σ H ↔ G ∈ MPStar σ H := by
  classical
  let k := hadamardExp H.numVerts
  have hk : 4 * H.numVerts ^ 2 + 1 < 2 ^ k := four_mul_sq_add_one_lt_two_pow_hadamardExp H.numVerts
  constructor
  · rintro ⟨h01⟩
    by_cases hg0 : G.numVerts = 0
    · refine ⟨⟨fun v ↦ (Nat.not_lt_zero v.1 (hg0 ▸ v.2)).elim, fun r t ↦ ?_⟩⟩
      have v := t ⟨0, by have := har r; omega⟩
      exact (Nat.not_lt_zero v.1 (hg0 ▸ v.2)).elim
    have hg_pos : 0 < G.numVerts := Nat.pos_of_ne_zero hg0
    have hm_pos : 0 < H.numVerts := by
      have v := h01 (blowupVertex k ⟨0, hg_pos⟩ ⟨0, Nat.two_pow_pos k⟩)
      exact Nat.pos_of_ne_zero (Fin.pos v).ne'
    -- Pigeonhole in each fiber `V_g` of size `2 ^ k`: some color `h(g)` appears `≥ ⌈2^k / m⌉`
    -- times.
    have hfiber : ∀ g : Fin G.numVerts, ∃ y : Fin H.numVerts,
        2 ^ k ≤ (Finset.univ.filter fun a : Fin (2 ^ k) ↦ h01 (blowupVertex k g a) = y).card *
          H.numVerts := by
      intro g
      by_contra hall
      push Not at hall
      have hsum : (∑ y : Fin H.numVerts,
          (Finset.univ.filter fun a : Fin (2 ^ k) ↦ h01 (blowupVertex k g a) = y).card) =
          2 ^ k := by
        rw [← Finset.card_biUnion]
        · convert Finset.card_fin (2 ^ k); ext a; simp
        · intro y₁ _ y₂ _ hne
          exact Finset.disjoint_left.mpr fun a h1 h2 ↦ hne <| by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact h1.symm.trans h2
      have hlt : (∑ y : Fin H.numVerts,
          (Finset.univ.filter fun a : Fin (2 ^ k) ↦ h01 (blowupVertex k g a) = y).card *
            H.numVerts) < ∑ _y : Fin H.numVerts, 2 ^ k :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun y _ ↦ hall y
      rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm] at hlt
      exact lt_irrefl _ hlt
    choose f hf using hfiber
    let A (g : Fin G.numVerts) : Finset (Fin (2 ^ k)) :=
      Finset.univ.filter fun a ↦ h01 (blowupVertex k g a) = f g
    -- Note `|A g| * m ≥ 2 ^ k > 4 * m ^ 2`, so `|A g| ≥ 1` and `|A g₁| * |A g₂| > 2 ^ k`.
    have hA_mul_gt : ∀ g₁ g₂ : Fin G.numVerts, 2 ^ k < (A g₁).card * (A g₂).card := by
      intro g₁ g₂
      -- In fact `(|A g|)^2 * m^2 ≥ 2^(2k) > 2^k * m^2` since `2^k > 4 m^2 + 1 > m^2`.
      have h1 := hf g₁
      have h2 := hf g₂
      have hprod : 2 ^ k * 2 ^ k ≤ ((A g₁).card * (A g₂).card) * H.numVerts ^ 2 := by
        calc 2 ^ k * 2 ^ k ≤ ((A g₁).card * H.numVerts) * ((A g₂).card * H.numVerts) :=
              Nat.mul_le_mul h1 h2
          _ = ((A g₁).card * (A g₂).card) * H.numVerts ^ 2 := by ring
      have hstrict : (2 ^ k) * H.numVerts ^ 2 < 2 ^ k * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_left (by nlinarith) (Nat.two_pow_pos k)
      exact lt_of_mul_lt_mul_right (hstrict.trans_le hprod) (Nat.zero_le _)
    -- Every `A g` is nonempty.
    have hA_nonempty : ∀ g : Fin G.numVerts, (A g).Nonempty := fun g ↦ by
      refine Finset.card_pos.mp ?_
      have := hA_mul_gt g g
      by_contra h0
      have hc : (A g).card = 0 := by omega
      rw [hc, zero_mul] at this; omega
    -- Construct the homomorphism `f : G → H`.
    refine ⟨⟨f, fun r t ↦ ?_⟩⟩
    have hr2 : 2 ≤ σ.arity r := har r
    -- Helper evaluating `h01.map_rel` on `(blowupVertex k (t s) (a s))`.
    have hstep : ∀ a₀ a₁ : Fin (2 ^ k), a₀ ∈ A (t ⟨0, by omega⟩) → a₁ ∈ A (t ⟨1, by omega⟩) →
        poset01EmbedStar (resolveStarByWalsh (G.struct.interp r t) a₀.1 a₁.1) ≤
          H.struct.interp r (f ∘ t) := by
      intro a₀ a₁ ha₀ ha₁
      let a (s : Fin (σ.arity r)) : Fin (2 ^ k) :=
        if s.1 = 0 then a₀ else if s.1 = 1 then a₁ else (hA_nonempty (t s)).choose
      have ha_mem : ∀ s, a s ∈ A (t s) := by
        intro s
        by_cases hs0 : s.1 = 0
        · have hs : s = ⟨0, by omega⟩ := Fin.ext hs0
          dsimp only [a]; rw [hs]; simpa using ha₀
        · by_cases hs1 : s.1 = 1
          · have hs : s = ⟨1, by omega⟩ := Fin.ext hs1
            dsimp only [a]; rw [hs]; simpa using ha₁
          · simp [a, hs0, hs1, (hA_nonempty (t s)).choose_spec]
      let t' : Fin (σ.arity r) → Fin (G.numVerts * 2 ^ k) := fun s ↦ blowupVertex k (t s) (a s)
      have hrel := h01.map_rel r t'
      have hcomp : h01 ∘ t' = f ∘ t := funext fun s ↦ (Finset.mem_filter.mp (ha_mem s)).2
      have hbase : (fun s : Fin (σ.arity r) ↦
          (⟨(t' s).1 / 2 ^ k,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (t' s).2 (mul_comm _ _))⟩ :
            Fin G.numVerts)) = t :=
        funext fun s ↦ Fin.ext (blowupVertex_div k (t s) (a s))
      have hi₁ : (if h0 : 0 < σ.arity r then (t' ⟨0, h0⟩).1 % 2 ^ k else 0) = a₀.1 := by
        have h0 : 0 < σ.arity r := by omega
        simp [h0, t', a]
      have hi₂ : (if h1 : 1 < σ.arity r then (t' ⟨1, h1⟩).1 % 2 ^ k else 0) = a₁.1 := by
        have h1 : 1 < σ.arity r := by omega
        simp [h1, t', a]
      rw [← hcomp, ← hbase, ← hi₁, ← hi₂]
      exact hrel
    -- Also extract disjoint equal-size `B₁ ⊆ A(t 0), B₂ ⊆ A(t 1)` and apply `walshEntry`
    -- non-monochromaticity on `.star`-tuples.
    cases hval : G.struct.interp r t with
    | zero =>
      obtain ⟨a₀, ha₀⟩ := hA_nonempty (t ⟨0, by omega⟩)
      obtain ⟨a₁, ha₁⟩ := hA_nonempty (t ⟨1, by omega⟩)
      simpa [hval, resolveStarByWalsh] using hstep a₀ a₁ ha₀ ha₁
    | one =>
      obtain ⟨a₀, ha₀⟩ := hA_nonempty (t ⟨0, by omega⟩)
      obtain ⟨a₁, ha₁⟩ := hA_nonempty (t ⟨1, by omega⟩)
      simpa [hval, resolveStarByWalsh] using hstep a₀ a₁ ha₀ ha₁
    | star =>
      obtain ⟨⟨a₀, ha₀, a₁, ha₁, htrue⟩, ⟨b₀, hb₀, b₁, hb₁, hfalse⟩⟩ :=
        walshEntry_nonmonochromatic_of_card_mul_gt k (hA_mul_gt (t ⟨0, by omega⟩) (t ⟨1, by omega⟩))
      have hone : (.one : PosetStar) ≤ H.struct.interp r (f ∘ t) := by
        simpa [hval, resolveStarByWalsh, htrue] using hstep a₀ a₁ ha₀ ha₁
      have hzero : (.zero : PosetStar) ≤ H.struct.interp r (f ∘ t) := by
        simpa [hval, resolveStarByWalsh, hfalse] using hstep b₀ b₁ hb₀ hb₁
      rw [(posetStar_eq_star_iff_zero_le_and_one_le _).mpr ⟨hzero, hone⟩]
  · rintro ⟨h⟩
    exact ⟨h.comp (starTo01ProjHom σ k G)⟩

/-- For every fixed signature `σ` and fixed exponent `k : ℕ`, the Hadamard blowup `starTo01 σ k` is
computable in polynomial time by a deterministic multi-tape Turing machine. -/
theorem computableInPolyTime_starTo01 (σ : FinSignature) (k : ℕ) :
    ComputableInPolyTime (starTo01 σ k) (encStar σ) (enc01 σ) := by
  let N : ℕ := 2 ^ k
  let nOut (raw : ℕ × List (List PosetStar)) : ℕ := raw.1 * N
  let eval (r : Fin σ.numRels) (raw : ℕ × List (List PosetStar)) (xs : List ℕ) : Poset01 :=
    let base := xs.map (· / N)
    let i₁ := if 0 < σ.arity r then xs.getD 0 0 % N else 0
    let i₂ := if 1 < σ.arity r then xs.getD 1 0 % N else 0
    resolveStarByWalsh (rawLookup .zero r.1 (σ.arity r) raw base) i₁ i₂
  refine computableInPolyTime_of_raw
    (computableInPolyTime_rawBuildStruct σ
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.id' (encIn := encRaw encPosetStar)).fst'.prod
          (ComputableInPolyTime.const N)))
      (eval := eval) fun r ↦ ?_)
    fun G ↦ toRaw_eq_rawBuildStruct (starTo01 σ k) (fun B ↦ nOut (toRaw B))
      (fun r B xs ↦ eval r (toRaw B) xs) (fun _ ↦ rfl) (fun B r t ↦ ?_) G
  · let InT := (ℕ × List (List PosetStar)) × List ℕ
    let encInT : InT ↪ List Bool := encPair (encRaw encPosetStar) (encList encUnary)
    have hp := ComputableInPolyTime.id' (encIn := encInT)
    have hdivN : ComputableInPolyTime (fun x : ℕ ↦ x / N) encUnary encUnary :=
      computableInPolyTime_unary_div.comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).prod (ComputableInPolyTime.const N))
    have hmodN : ComputableInPolyTime (fun x : ℕ ↦ x % N) encUnary encUnary :=
      computableInPolyTime_unary_mod.comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).prod (ComputableInPolyTime.const N))
    have hbase : ComputableInPolyTime (fun p : InT ↦ p.2.map (· / N)) encInT
        (encList encUnary) :=
      (ComputableInPolyTime.map hdivN).comp hp.snd'
    have hval := computableInPolyTime_rawLookup PosetStar.zero r.1 (σ.arity r) hp.fst' hbase
    have hi₁ : ComputableInPolyTime
        (fun p : InT ↦ if 0 < σ.arity r then p.2.getD 0 0 % N else 0) encInT encNat := by
      refine ComputableInPolyTime.unary_to_binary.comp ?_
      by_cases h0 : 0 < σ.arity r
      · exact (hmodN.comp
          (ComputableInPolyTime.listGetDWithInput hp.snd'
            (ComputableInPolyTime.const 0) 0)).of_enc_eq fun p ↦ by simp [h0]
      · exact (ComputableInPolyTime.const (encOut := encUnary) 0).of_enc_eq fun p ↦ by simp [h0]
    have hi₂ : ComputableInPolyTime
        (fun p : InT ↦ if 1 < σ.arity r then p.2.getD 1 0 % N else 0) encInT encNat := by
      refine ComputableInPolyTime.unary_to_binary.comp ?_
      by_cases h1 : 1 < σ.arity r
      · exact (hmodN.comp
          (ComputableInPolyTime.listGetDWithInput hp.snd'
            (ComputableInPolyTime.const 1) 0)).of_enc_eq fun p ↦ by simp [h1]
      · exact (ComputableInPolyTime.const (encOut := encUnary) 0).of_enc_eq fun p ↦ by simp [h1]
    have hw : ComputableInPolyTime
        (fun p : InT ↦ walshEntry
          (if 0 < σ.arity r then p.2.getD 0 0 % N else 0)
          (if 1 < σ.arity r then p.2.getD 1 0 % N else 0)) encInT encBool :=
      computableInPolyTime_walshEntry.comp (hi₁.prod hi₂)
    have hcomb : ComputableInPolyTime
        (fun q : PosetStar × Bool ↦
          match q.1 with
          | .zero => Poset01.zero
          | .one => .one
          | .star => if q.2 then .one else .zero)
        (encPair encPosetStar encBool) encPoset01 := ComputableInPolyTime.of_finite _
    exact (hcomb.comp (hval.prod hw)).of_enc_eq fun p ↦ by
      dsimp [eval, resolveStarByWalsh]
  · let base : Fin (σ.arity r) → Fin B.numVerts := fun s ↦
      ⟨(t s).1 / N, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (t s).2 (mul_comm _ _))⟩
    have hbase_eq : (tupleToList t).map (· / N) = tupleToList base := by
      refine List.ext_getElem (by simp) fun s h1 h2 ↦ by simp [base]
    have hi₁ : (if 0 < σ.arity r then (tupleToList t).getD 0 0 % N else 0) =
        (if h0 : 0 < σ.arity r then (t ⟨0, h0⟩).1 % N else 0) := by
      split_ifs with h0
      · rw [getD_tupleToList t ⟨0, h0⟩ 0]
      · rfl
    have hi₂ : (if 1 < σ.arity r then (tupleToList t).getD 1 0 % N else 0) =
        (if h1 : 1 < σ.arity r then (t ⟨1, h1⟩).1 % N else 0) := by
      split_ifs with h1
      · rw [getD_tupleToList t ⟨1, h1⟩ 0]
      · rfl
    have h0 : rawLookup .zero r.1 (σ.arity r) (toRaw B) ((tupleToList t).map (· / N)) =
        B.struct.interp r base := by rw [hbase_eq, rawLookup_toRaw]
    dsimp only [eval]
    rw [h0, hi₁, hi₂]
    rfl

/-! ### 3. Theorem 4.1 (`thm:mpstardichotomy`) and Arity-1 Counterexample -/

/-- **Theorem 4.1 (`thm:mpstardichotomy`, `mpartition_arxiv.tex:301,305-306`)**, problem-level form:
for every finite signature `σ` whose symbols all have arity at least `2` and every finite
`(⋆, σ)`-structure `H`, the problems `MP^σ(H)` and `MP_⋆^σ(H)` are polynomial-time equivalent. -/
theorem polyTimeEquiv_mp_mpStar {σ : FinSignature} (har : ∀ r : Fin σ.numRels, 2 ≤ σ.arity r)
    (H : FinRelStruct σ PosetStar) :
    PolyTimeEquiv (enc01 σ) (encStar σ) (MP σ H) (MPStar σ H) :=
  ⟨polyTimeReducible_mp_mpStar σ H,
   ⟨starTo01 σ (hadamardExp H.numVerts),
    computableInPolyTime_starTo01 σ (hadamardExp H.numVerts),
    fun G ↦ (starTo01_mem_mp_iff har H G).symm⟩⟩

/-- **Theorem 4.1 (`thm:mpstardichotomy`, `mpartition_arxiv.tex:301`)**, family-level form: for
every finite signature `σ` whose relation symbols all have arity at least `2`, the problem families
`MP^σ` and `MP_⋆^σ` are polynomial-time equivalent. -/
theorem thm_mpstardichotomy {σ : FinSignature} (har : ∀ r : Fin σ.numRels, 2 ≤ σ.arity r) :
    FamilyPolyTimeEquiv
      (encStar σ) (enc01 σ) (MP σ)
      (encStar σ) (encStar σ) (MPStar σ) :=
  ⟨⟨id, ComputableInPolyTime.id', fun H _ ↦ ⟨trivial, polyTimeEquiv_mp_mpStar har H⟩⟩,
   ⟨id, ComputableInPolyTime.id', fun H _ ↦ ⟨trivial, (polyTimeEquiv_mp_mpStar har H).symm⟩⟩⟩

/-- **Theorem 4.1 (`thm:mpstardichotomy`, `mpartition_arxiv.tex:301,344`)** specialized to graphs:
the graph problem families `MP` and `MP_⋆` are polynomial-time equivalent. -/
theorem thm_mpstardichotomy_graph :
    FamilyPolyTimeEquiv
      (encStar FinSignature.dirGraphSig) (enc01 FinSignature.dirGraphSig) MPGraph
      (encStar FinSignature.dirGraphSig) (encStar FinSignature.dirGraphSig) MPStarGraph :=
  thm_mpstardichotomy fun _ ↦ le_rfl

/-- Dichotomy equivalence between `MP^σ` and `MP_⋆^σ` when all symbols have arity at least `2`
(`mpartition_arxiv.tex:93,301`). -/
theorem hasPNPDichotomy_mp_iff_mpStar {σ : FinSignature}
    (har : ∀ r : Fin σ.numRels, 2 ≤ σ.arity r) :
    HasPNPDichotomy (enc01 σ) (MP σ) ↔ HasPNPDichotomy (encStar σ) (MPStar σ) :=
  (thm_mpstardichotomy har).hasPNPDichotomy_iff

/-- **Source note counterexample for unary symbols (`mpartition_arxiv.tex:301,401-406`)**: over the
unary signature `σ = {U^(1)}`, the nontrivial `2`-vertex `01`-structure `H` with `U(0) = 0` and
`U(1) = 1` satisfies Observation 2.8 (`IsNontrivialTarget H`) and `MP^σ(H) = Set.univ`, yet
`MP_⋆^σ(H) ≠ Set.univ` (since `({0}, U(0) = ⋆) ∉ MP_⋆^σ(H)`), so there is **no** map
(polynomial-time
or otherwise) reducing `MP_⋆^σ(H)` to `MP^σ(H)`. Thus the arity hypothesis `∀ r, 2 ≤ σ.arity r`
(needed to index two distinct tuple coordinates `(i₁, i₂)` in `mpartition_arxiv.tex:405`) is sharp.
-/
theorem mp_not_reducible_from_mpStar_unary_counterexample :
    let σ := FinSignature.singleRelSig 1
    ∃ H : FinRelStruct σ PosetStar,
      IsNontrivialTarget H ∧
      MP σ H = Set.univ ∧
      MPStar σ H ≠ Set.univ ∧
      ¬ ∃ f : FinRelStruct σ PosetStar → FinRelStruct σ Poset01,
          ∀ G, G ∈ MPStar σ H ↔ f G ∈ MP σ H := by
  intro σ
  let H : FinRelStruct σ PosetStar :=
    { numVerts := 2
      struct := { interp := fun _ t ↦ if t 0 = 0 then .zero else .one } }
  have hnt : IsNontrivialTarget H := by
    rintro ⟨x, hx⟩
    have h0 := hx 0
    fin_cases x <;> simp [H] at h0
  have huniv : MP σ H = Set.univ := by
    refine Set.eq_univ_of_forall fun G ↦ ?_
    refine ⟨⟨fun v ↦ match G.struct.interp 0 ![v] with | .zero => 0 | .one => 1, fun r (t : Fin 1 →
      Fin G.numVerts) ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    have ht : t = ![t 0] := by ext s; fin_cases s; rfl
    change poset01EmbedStar (G.struct.interp 0 t) ≤
      if (match G.struct.interp 0 ![t 0] with | .zero => (0 : Fin 2) | .one => 1) = 0
      then PosetStar.zero else PosetStar.one
    have h0 : ![t 0] = t := ht.symm
    rw [h0]
    generalize G.struct.interp 0 t = c
    cases c <;> decide
  have hne_univ : MPStar σ H ≠ Set.univ := by
    intro heq
    have hmem : allStarOne σ PosetStar ∈ MPStar σ H := by rw [heq]; trivial
    exact (obs_trivial_star H).2.mp hnt hmem
  refine ⟨H, hnt, huniv, hne_univ, ?_⟩
  rintro ⟨f, hf⟩
  have hmem : allStarOne σ PosetStar ∈ MPStar σ H := (hf _).mpr (by rw [huniv]; trivial)
  exact (obs_trivial_star H).2.mp hnt hmem

/-! ### 4. Joint Non-Vacuity Witness -/

/-- Unconditional non-vacuity witness for Theorem 4.1 on a genuine nontrivial `3`-vertex `⋆`-graph
having `0`-, `1`-, and `⋆`-edges, with both positive and negative instances for `MP` and `MP_⋆`. -/
theorem thm_mpstardichotomy_nonvacuous :
    ∃ H : FinRelStruct FinSignature.dirGraphSig PosetStar,
      H.numVerts = 3 ∧
      IsNontrivialTarget H ∧
      (MPGraph H).Nonempty ∧ MPGraph H ≠ Set.univ ∧
      (MPStarGraph H).Nonempty ∧ MPStarGraph H ≠ Set.univ ∧
      PolyTimeEquiv (enc01 FinSignature.dirGraphSig) (encStar FinSignature.dirGraphSig)
        (MPGraph H) (MPStarGraph H) := by
  let H : FinRelStruct FinSignature.dirGraphSig PosetStar :=
    { numVerts := 3
      struct :=
        { interp := fun _ t ↦
            if t 0 = t 1 then .zero
            else if t 0 = 0 ∧ t 1 = 1 then .one
            else .star } }
  have hnt : IsNontrivialTarget H := by
    rintro ⟨x, hx⟩
    have h0 := hx 0
    simp [H] at h0
  let G0 : FinRelStruct FinSignature.dirGraphSig Poset01 :=
    { numVerts := 2
      struct := { interp := fun _ t ↦ if t 0 = 0 ∧ t 1 = 1 then .one else .zero } }
  have hG0_in : G0 ∈ MPGraph H := by
    refine ⟨⟨fun v : Fin 2 ↦ (⟨v.1, by omega⟩ : Fin 3), fun r (t : Fin 2 → Fin 2) ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    change poset01EmbedStar (if t 0 = 0 ∧ t 1 = 1 then Poset01.one else .zero) ≤
      if (⟨(t 0).1, _⟩ : Fin 3) = ⟨(t 1).1, _⟩ then PosetStar.zero
      else if (⟨(t 0).1, _⟩ : Fin 3) = 0 ∧ (⟨(t 1).1, _⟩ : Fin 3) = 1 then .one else .star
    generalize t 0 = a, t 1 = b
    fin_cases a <;> fin_cases b <;> decide
  let Gloop : FinRelStruct FinSignature.dirGraphSig Poset01 :=
    { numVerts := 1
      struct := { interp := fun _ _ ↦ .one } }
  have hGloop_out : Gloop ∉ MPGraph H := by
    rintro ⟨f⟩
    have := f.map_rel 0 ![⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩]
    simp [Gloop, H] at this
  refine ⟨H, rfl, hnt, ⟨G0, hG0_in⟩,
    fun hu ↦ hGloop_out (by rw [hu]; trivial),
    ⟨lift01ToStar G0, hG0_in⟩,
    fun hu ↦ (obs_trivial_star H).2.mp hnt (by
      have hm : allStarOne FinSignature.dirGraphSig PosetStar ∈ MPStarGraph H := by
        rw [hu]; trivial
      exact hm),
    polyTimeEquiv_mp_mpStar (fun _ ↦ le_rfl) H⟩

end Papers.arxiv_2107_13809
