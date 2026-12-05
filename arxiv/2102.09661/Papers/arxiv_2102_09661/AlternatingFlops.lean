module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09661.AlternatingRowBlock

/-!
# Sparsity Bounds and Operation Count of Alternating Row-Block Solver (`\ref{sec:details2}`)

This module proves the row-block variable and active-equation sparsity bounds and the `O(n² b² N)`
arithmetic operation-count estimate (`draft.tex:450-454`) inside
`namespace Papers.arxiv_2102_09661`.
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators

section SparsityAndFlops

/-- For every row block `p = toLex (i, ℓ)`, the number of unknown entries in `[X_i]_ℓ` is at most
`4 * b + 2`. -/
theorem card_rowBlockVars_le (n b m : ℕ) (p : RowBlockIdx n m) :
    (rowBlockVars n b m p).card ≤ 4 * b + 2 := by
  let S : Finset (Fin n) :=
    intervalSet n (ofLex p).2.1 b ∪ intervalSet n (sliceIndex b (ofLex p).1.1) b
  have hmap : (rowBlockVars n b m p).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ v.1.2.2) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_)
    · rw [Finset.mem_coe, mem_rowBlockVars_iff] at hv
      have hr : v.1.2.1 = (ofLex p).2 := by rw [← hv, varRowBlock_row]
      have hi : v.1.1 = (ofLex p).1 := by rw [← hv, varRowBlock_slice]
      have hnot : (ofLex p).2 ∉ intervalSet n (sliceIndex b (ofLex p).1.1) (2 * b) := by
        rw [← hr, ← hi]; exact v.2.1
      have hmem := v.2.2
      rw [hr, hi, mem_unknownSliceSupport_iff] at hmem
      have hnb : ¬ natDist (ofLex p).2.1 (sliceIndex b (ofLex p).1.1) ≤ b := fun hb ↦
        hnot (mem_intervalSet_iff.mpr (by omega))
      rw [Finset.mem_coe, Finset.mem_union, mem_intervalSet_iff, mem_intervalSet_iff]
      rcases hmem with h1 | h2 | h3
      · exact Or.inl (by rwa [natDist_comm])
      · exact False.elim (hnb h2)
      · exact Or.inr h3
    · rw [Finset.mem_coe, mem_rowBlockVars_iff] at hv₁ hv₂
      have heq := hv₁.trans hv₂.symm
      have h1 : v₁.1.1 = v₂.1.1 := by rw [← varRowBlock_slice v₁, ← varRowBlock_slice v₂, heq]
      have h2 : v₁.1.2.1 = v₂.1.2.1 := by rw [← varRowBlock_row v₁, ← varRowBlock_row v₂, heq]
      exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h))
  calc (rowBlockVars n b m p).card
      ≤ S.card := hmap
    _ ≤ (intervalSet n (ofLex p).2.1 b).card +
          (intervalSet n (sliceIndex b (ofLex p).1.1) b).card :=
        Finset.card_union_le _ _
    _ ≤ (2 * b + 1) + (2 * b + 1) :=
        Nat.add_le_add (card_intervalSet_le _ _ _) (card_intervalSet_le _ _ _)
    _ = 4 * b + 2 := by omega

/-- For every `(i, ℓ)`, the number of variables in `rowBlockVars` is also at most `n`. -/
theorem card_rowBlockVars_le_n (n b m : ℕ) (p : RowBlockIdx n m) :
    (rowBlockVars n b m p).card ≤ n := by
  have hmap : (rowBlockVars n b m p).card ≤ (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ v.1.2.2)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_)
    rw [Finset.mem_coe, mem_rowBlockVars_iff] at hv₁ hv₂
    have heq := hv₁.trans hv₂.symm
    have h1 : v₁.1.1 = v₂.1.1 := by rw [← varRowBlock_slice v₁, ← varRowBlock_slice v₂, heq]
    have h2 : v₁.1.2.1 = v₂.1.2.1 := by rw [← varRowBlock_row v₁, ← varRowBlock_row v₂, heq]
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h))
  simpa using hmap

/-- Subset of equations in `SylvesterEqIdx n b m` whose row can have a nonzero entry on row block
`p = toLex (i, ℓ)`. -/
def rowBlockEqs (n b m : ℕ) (p : RowBlockIdx n m) : Finset (SylvesterEqIdx n b m) :=
  Finset.univ.filter fun e ↦
    (e.1.1 = (ofLex p).1 ∨ e.1.2.1 = (ofLex p).1) ∧
      (e.1.2.2.1 = (ofLex p).2 ∨ e.1.2.2.2 = (ofLex p).2)

/-- Definitional unfolding of `rowBlockEqs`. -/
theorem rowBlockEqs_def (n b m : ℕ) (p : RowBlockIdx n m) :
    rowBlockEqs n b m p = Finset.univ.filter fun e ↦
      (e.1.1 = (ofLex p).1 ∨ e.1.2.1 = (ofLex p).1) ∧
        (e.1.2.2.1 = (ofLex p).2 ∨ e.1.2.2.2 = (ofLex p).2) := by rfl

/-- Membership criterion for `rowBlockEqs`. -/
@[simp, grind =] theorem mem_rowBlockEqs_iff {n b m : ℕ} {p : RowBlockIdx n m}
    {e : SylvesterEqIdx n b m} :
    e ∈ rowBlockEqs n b m p ↔
      (e.1.1 = (ofLex p).1 ∨ e.1.2.1 = (ofLex p).1) ∧
        (e.1.2.2.1 = (ofLex p).2 ∨ e.1.2.2.2 = (ofLex p).2) := by
  simp [rowBlockEqs]

/-- Every nonzero entry of `sylvesterMatrix b M` on a variable in row block `p` comes from an
equation in `rowBlockEqs n b m p`. -/
theorem sylvesterMatrix_eq_zero_of_notMem_rowBlockEqs {n b m : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) {p : RowBlockIdx n m}
    {e : SylvesterEqIdx n b m} {v : SylvesterVarIdx n b m}
    (hv : varRowBlock v = p) (he : e ∉ rowBlockEqs n b m p) :
    sylvesterMatrix b M e v = 0 := by
  rw [mem_rowBlockEqs_iff] at he
  have h1 : v.1.1 = (ofLex p).1 := by rw [← hv, varRowBlock_slice]
  have h2 : v.1.2.1 = (ofLex p).2 := by rw [← hv, varRowBlock_row]
  rw [sylvesterMatrix_apply, h1, h2]
  by_cases hs : e.1.1 = (ofLex p).1 ∨ e.1.2.1 = (ofLex p).1
  · have hr : ¬ (e.1.2.2.1 = (ofLex p).2 ∨ e.1.2.2.2 = (ofLex p).2) := fun hr ↦ he ⟨hs, hr⟩
    push Not at hr
    simp [hr.1.symm, hr.2.symm]
  · push Not at hs
    simp [hs.1.symm, hs.2.symm]

private lemma ord_pair_inj {α : Type*} [LinearOrder α] {p a₁ b₁ a₂ b₂ : α}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (hm₁ : a₁ = p ∨ b₁ = p) (hm₂ : a₂ = p ∨ b₂ = p)
    (heq : (if a₁ = p then b₁ else a₁) = (if a₂ = p then b₂ else a₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases lt_trichotomy (if a₁ = p then b₁ else a₁) p with hlt | heqp | hgt
  · have ha₁ : a₁ ≠ p := fun h ↦ by simp [h] at hlt; exact hlt.asymm (h ▸ h₁)
    have ha₂ : a₂ ≠ p := fun h ↦ by rw [heq] at hlt; simp [h] at hlt; exact hlt.asymm (h ▸ h₂)
    simp only [ha₁, ha₂, ↓reduceIte] at heq
    exact ⟨heq, (hm₁.resolve_left ha₁).trans (hm₂.resolve_left ha₂).symm⟩
  · exfalso
    split_ifs at heqp with h
    · exact h₁.ne (h.trans heqp.symm)
    · exact h heqp
  · have ha₁ : a₁ = p := by_contra fun h ↦ by
      simp [h] at hgt; exact hgt.not_gt ((hm₁.resolve_left h) ▸ h₁)
    have ha₂ : a₂ = p := by_contra fun h ↦ by
      rw [heq] at hgt; simp [h] at hgt; exact hgt.not_gt ((hm₂.resolve_left h) ▸ h₂)
    simp only [ha₁, ha₂, ↓reduceIte] at heq
    exact ⟨ha₁.trans ha₂.symm, heq⟩

/-- Tight cardinality bound: `(rowBlockEqs n b m p).card ≤ (m - 1) * (n - 1)`. -/
theorem card_rowBlockEqs_le_tight (n b m : ℕ) (p : RowBlockIdx n m) :
    (rowBlockEqs n b m p).card ≤ (m - 1) * (n - 1) := by
  let S : Finset (Fin m × Fin n) :=
    (Finset.univ.erase (ofLex p).1) ×ˢ (Finset.univ.erase (ofLex p).2)
  let f : SylvesterEqIdx n b m → Fin m × Fin n := fun e ↦
    (if e.1.1 = (ofLex p).1 then e.1.2.1 else e.1.1,
     if e.1.2.2.1 = (ofLex p).2 then e.1.2.2.2 else e.1.2.2.1)
  have hle : (rowBlockEqs n b m p).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn f (fun e _ ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_erase, Finset.mem_erase]
      refine ⟨⟨?_, Finset.mem_univ _⟩, ⟨?_, Finset.mem_univ _⟩⟩
      · dsimp [f]; split_ifs with h1
        · exact (h1 ▸ e.2.1).ne'
        · exact h1
      · dsimp [f]; split_ifs with h2
        · exact (h2 ▸ e.2.2.1).ne'
        · exact h2
    · rw [Finset.mem_coe, mem_rowBlockEqs_iff] at he₁ he₂
      have hs := ord_pair_inj e₁.2.1 e₂.2.1 he₁.1 he₂.1 (congrArg Prod.fst h)
      have hr := ord_pair_inj e₁.2.2.1 e₂.2.2.1 he₁.2 he₂.2 (congrArg Prod.snd h)
      exact Subtype.ext (Prod.ext hs.1 (Prod.ext hs.2 (Prod.ext hr.1 hr.2)))
  have hS : S.card = (m - 1) * (n - 1) := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, Finset.card_fin]
  exact hle.trans_eq hS

/-- For every `(i, ℓ)`, the number of active equations in `rowBlockEqs n b m p` is at most
`2 * (m - 1) * n`. -/
theorem card_rowBlockEqs_le (n b m : ℕ) (p : RowBlockIdx n m) :
    (rowBlockEqs n b m p).card ≤ 2 * (m - 1) * n := by
  calc (rowBlockEqs n b m p).card
      ≤ (m - 1) * (n - 1) := card_rowBlockEqs_le_tight n b m p
    _ ≤ (m - 1) * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
    _ ≤ 2 * ((m - 1) * n) := Nat.le_mul_of_pos_left _ (by omega)
    _ = 2 * (m - 1) * n := by ring

/-- Weakened active-equation bound `(rowBlockEqs n b m p).card ≤ 2 * m * n`. -/
theorem card_rowBlockEqs_le_two_mul (n b m : ℕ) (p : RowBlockIdx n m) :
    (rowBlockEqs n b m p).card ≤ 2 * m * n :=
  (card_rowBlockEqs_le n b m p).trans (by nlinarith [Nat.sub_le m 1])

/-- Arithmetic operation count for forming and solving one `k × k` block normal least-squares
problem from `r` active equations: `2 r k²` ops to form `L_Bᵀ L_B`, `10 r k` ops for the
sparse active-equation right-hand side `L_Bᵀ (b - L_{¬B} x_{¬B})`, and `k³ + 2 k²` ops for
the Cholesky/Gaussian factorization and triangular solves. -/
def blockLeastSquaresFlops (r k : ℕ) : ℕ :=
  2 * r * k ^ 2 + 10 * r * k + k ^ 3 + 2 * k ^ 2

/-- Definitional unfolding of `blockLeastSquaresFlops`. -/
theorem blockLeastSquaresFlops_def (r k : ℕ) :
    blockLeastSquaresFlops r k = 2 * r * k ^ 2 + 10 * r * k + k ^ 3 + 2 * k ^ 2 := by rfl

/-- Arithmetic operation count for updating row block `p : RowBlockIdx n m`. -/
def rowBlockOpCount (n b m : ℕ) (p : RowBlockIdx n m) : ℕ :=
  blockLeastSquaresFlops (rowBlockEqs n b m p).card (rowBlockVars n b m p).card

/-- Definitional unfolding of `rowBlockOpCount`. -/
theorem rowBlockOpCount_def (n b m : ℕ) (p : RowBlockIdx n m) :
    rowBlockOpCount n b m p =
      blockLeastSquaresFlops (rowBlockEqs n b m p).card (rowBlockVars n b m p).card := by rfl

/-- Worst-case per-row-block arithmetic operation count `rowBlockSolveFlops n b m` across all row
blocks `(i, ℓ)`. -/
def rowBlockSolveFlops (n b m : ℕ) : ℕ :=
  (Finset.univ : Finset (RowBlockIdx n m)).sup (rowBlockOpCount n b m)

/-- Definitional unfolding of `rowBlockSolveFlops`. -/
theorem rowBlockSolveFlops_def (n b m : ℕ) :
    rowBlockSolveFlops n b m =
      (Finset.univ : Finset (RowBlockIdx n m)).sup (rowBlockOpCount n b m) := by rfl

/-- Total arithmetic operation count for one full alternating sweep over all `m * n` row
blocks. -/
def alternatingSweepFlops (n b m : ℕ) : ℕ :=
  ∑ p : RowBlockIdx n m, rowBlockOpCount n b m p

/-- Definitional unfolding of `alternatingSweepFlops`. -/
theorem alternatingSweepFlops_def (n b m : ℕ) :
    alternatingSweepFlops n b m = ∑ p : RowBlockIdx n m, rowBlockOpCount n b m p := by rfl

/-- Total arithmetic operation count for `N` full sweeps of `alternatingRowSweep`. -/
def alternatingTotalFlops (n b m N : ℕ) : ℕ :=
  N * alternatingSweepFlops n b m

/-- Definitional unfolding of `alternatingTotalFlops`. -/
theorem alternatingTotalFlops_def (n b m N : ℕ) :
    alternatingTotalFlops n b m N = N * alternatingSweepFlops n b m := by rfl

private lemma blockLeastSquaresFlops_mono {r₁ r₂ k₁ k₂ : ℕ} (hr : r₁ ≤ r₂) (hk : k₁ ≤ k₂) :
    blockLeastSquaresFlops r₁ k₁ ≤ blockLeastSquaresFlops r₂ k₂ := by
  dsimp only [blockLeastSquaresFlops]
  gcongr

/-- Worst-case comparison bounding `rowBlockSolveFlops n b m` by the `(4b + 2)`-unknown,
`2mn`-equation normal solve cost. -/
theorem rowBlockSolveFlops_le_worstCase (n b m : ℕ) :
    rowBlockSolveFlops n b m ≤ blockLeastSquaresFlops (2 * m * n) (4 * b + 2) := by
  rw [rowBlockSolveFlops_def, Finset.sup_le_iff]
  intro p _
  exact blockLeastSquaresFlops_mono (card_rowBlockEqs_le_two_mul n b m p)
    (card_rowBlockVars_le n b m p)

/-- Per-row-block flop bound: when `4 * b + 2 ≤ n`, `rowBlockSolveFlops n b m` is bounded by
`192 * m * n * (b + 1) ^ 2` (`O(m n b²)`). -/
theorem rowBlockSolveFlops_bound {n b m : ℕ} (hn : 4 * b + 2 ≤ n) :
    rowBlockSolveFlops n b m ≤ 192 * m * n * (b + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : rowBlockSolveFlops n b 0 = 0 := by
      rw [rowBlockSolveFlops_def]
      exact le_antisymm (Finset.sup_le fun p _ ↦ Fin.elim0 (ofLex p).1) (Nat.zero_le _)
    simp [hzero]
  · have h4b : 4 * b + 2 ≤ 4 * (b + 1) := by omega
    have h4b_sq : (4 * b + 2) ^ 2 ≤ 16 * (b + 1) ^ 2 := by nlinarith
    have hb1 : 4 * b + 2 ≤ 4 * (b + 1) ^ 2 := by nlinarith
    have h1m : 1 ≤ m := hm
    have h1n : 1 ≤ n := by omega
    have ht1 : 2 * (2 * m * n) * (4 * b + 2) ^ 2 ≤ 64 * m * n * (b + 1) ^ 2 :=
      (Nat.mul_le_mul_left _ h4b_sq).trans_eq (by ring)
    have ht2 : 10 * (2 * m * n) * (4 * b + 2) ≤ 80 * m * n * (b + 1) ^ 2 :=
      (Nat.mul_le_mul_left _ hb1).trans_eq (by ring)
    have ht3 : (4 * b + 2) ^ 3 ≤ 16 * m * n * (b + 1) ^ 2 := by
      calc (4 * b + 2) ^ 3 = (4 * b + 2) * (4 * b + 2) ^ 2 := by ring
        _ ≤ n * (16 * (b + 1) ^ 2) := Nat.mul_le_mul hn h4b_sq
        _ ≤ m * (n * (16 * (b + 1) ^ 2)) := Nat.le_mul_of_pos_left _ h1m
        _ = 16 * m * n * (b + 1) ^ 2 := by ring
    have ht4 : 2 * (4 * b + 2) ^ 2 ≤ 32 * m * n * (b + 1) ^ 2 := by
      calc 2 * (4 * b + 2) ^ 2 ≤ 2 * (16 * (b + 1) ^ 2) := Nat.mul_le_mul_left 2 h4b_sq
        _ = 1 * 1 * (32 * (b + 1) ^ 2) := by ring
        _ ≤ m * n * (32 * (b + 1) ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1m h1n)
        _ = 32 * m * n * (b + 1) ^ 2 := by ring
    calc rowBlockSolveFlops n b m
        ≤ blockLeastSquaresFlops (2 * m * n) (4 * b + 2) := rowBlockSolveFlops_le_worstCase n b m
      _ = 2 * (2 * m * n) * (4 * b + 2) ^ 2 + 10 * (2 * m * n) * (4 * b + 2) +
            (4 * b + 2) ^ 3 + 2 * (4 * b + 2) ^ 2 := by rfl
      _ ≤ 64 * m * n * (b + 1) ^ 2 + 80 * m * n * (b + 1) ^ 2 +
            16 * m * n * (b + 1) ^ 2 + 32 * m * n * (b + 1) ^ 2 := by gcongr
      _ = 192 * m * n * (b + 1) ^ 2 := by ring

/-- Total operation count bound for `\eqref{eq:update}`: for `4 * b + 2 ≤ n`, each row-block
update costs at most `C₁ * m * n * (b + 1)²` and `N` full sweeps cost at most
`C₂ * m² * n² * (b + 1)² * N` (`O(n² b² N)` for fixed `m`). -/
theorem alternatingRowSweep_flop_bound :
    ∃ C₁ C₂ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ n b m : ℕ, 4 * b + 2 ≤ n → rowBlockSolveFlops n b m ≤ C₁ * m * n * (b + 1) ^ 2) ∧
      (∀ n b m N : ℕ, 4 * b + 2 ≤ n →
        alternatingTotalFlops n b m N ≤ C₂ * m ^ 2 * n ^ 2 * (b + 1) ^ 2 * N) := by
  refine ⟨192, 192, by omega, by omega, fun n b m hn ↦ rowBlockSolveFlops_bound hn, ?_⟩
  intro n b m N hn
  have hsweep : alternatingSweepFlops n b m ≤ (m * n) * rowBlockSolveFlops n b m := by
    rw [alternatingSweepFlops_def]
    calc ∑ p : RowBlockIdx n m, rowBlockOpCount n b m p
        ≤ ∑ _p : RowBlockIdx n m, rowBlockSolveFlops n b m :=
          Finset.sum_le_sum fun p _ ↦ Finset.le_sup (f := rowBlockOpCount n b m) (Finset.mem_univ p)
      _ = (m * n) * rowBlockSolveFlops n b m := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_rowBlockIdx]
  calc alternatingTotalFlops n b m N
      = N * alternatingSweepFlops n b m := alternatingTotalFlops_def n b m N
    _ ≤ N * ((m * n) * rowBlockSolveFlops n b m) := Nat.mul_le_mul_left N hsweep
    _ ≤ N * ((m * n) * (192 * m * n * (b + 1) ^ 2)) :=
        Nat.mul_le_mul_left N (Nat.mul_le_mul_left (m * n) (rowBlockSolveFlops_bound hn))
    _ = 192 * m ^ 2 * n ^ 2 * (b + 1) ^ 2 * N := by ring

end SparsityAndFlops

end Papers.arxiv_2102_09661
