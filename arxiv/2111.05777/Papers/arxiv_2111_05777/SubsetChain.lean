module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2111_05777.CompleteHomog

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Order.Interval.Finset.Fin

/-!
# Order-Statistics Subset-Chain Identities and Convexity of Complete Homogeneous Polynomials

Combinatorial and convex-analytic foundations under standard Lean axioms for the light-traffic
occupancy polynomials $\alpha_q(P)$ in redundancy systems (`arXiv:2111.05777v2`):

1. **Order-statistics subset-chain and subset-family occupancy identities**: permutation tail
   subsets (`tailFinset`), the uniform-permutation subset-chain identity
   `avg_perm_sum_antitone_tailFinset_eq_prod_card_inv`, and the master subset-family identity
   `sum_prod_card_biUnion_inv_eq_avg_completeHomogPoly`.
2. **Convexity on the nonnegative orthant**: `convexOn_completeHomogPoly`, proved via the iterated
   exponential-moment representation $(q! : \mathbb{R}) h_q(x) = \mathbb{E}[(\sum_i x_i W_i)^q]$.

## Main declarations

* `tailFinset`, `avg_perm_sum_antitone_tailFinset_eq_prod_card_inv`,
  `sum_prod_card_biUnion_inv_eq_avg_completeHomogPoly`: permutation tail subsets, subset-chain
  identity, and master subset-family occupancy formula.
* `convexOn_completeHomogPoly`: convexity of `completeHomogPoly m q` on
  `{x : Fin m → ℝ | ∀ i, 0 ≤ x i}`.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 3.2: permutation-averaged complete
  homogeneous representation and convexity of $\alpha_q(P)$ via
  `sum_prod_card_biUnion_inv_eq_avg_completeHomogPoly` and `convexOn_completeHomogPoly`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2111_05777

/-! ### 3. Order-statistics subset-chain identity and master subset-family formula -/

/-- The `s`-th tail subset of `Fin N` along a permutation `π`, consisting of all `π j` with
`s.val ≤ j.val`. -/
def tailFinset {N : ℕ} (π : Equiv.Perm (Fin N)) (s : Fin N) : Finset (Fin N) :=
  (Finset.univ.filter fun j : Fin N ↦ s.val ≤ j.val).map π.toEmbedding

lemma tailFinset_def {N : ℕ} (π : Equiv.Perm (Fin N)) (s : Fin N) :
    tailFinset π s = (Finset.univ.filter fun j : Fin N ↦ s.val ≤ j.val).map π.toEmbedding := by
  rfl

@[simp, grind =]
theorem mem_tailFinset {N : ℕ} {π : Equiv.Perm (Fin N)} {s x : Fin N} :
    x ∈ tailFinset π s ↔ s ≤ π.symm x := by
  simp only [tailFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply, Fin.le_iff_val_le_val]
  exact ⟨fun ⟨j, hj, hπ⟩ ↦ by rwa [← hπ, π.symm_apply_apply],
    fun h ↦ ⟨π.symm x, h, π.apply_symm_apply x⟩⟩

@[simp, grind =]
theorem card_tailFinset {N : ℕ} (π : Equiv.Perm (Fin N)) (s : Fin N) :
    (tailFinset π s).card = N - s.val := by
  rw [tailFinset, Finset.card_map]
  have hfilter : (Finset.univ.filter fun j : Fin N ↦ s.val ≤ j.val) = Finset.Ici s := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_iff_val_le_val]
  rw [hfilter, Fin.card_Ici]

@[simp, grind =]
theorem tailFinset_zero {N : ℕ} (π : Equiv.Perm (Fin (N + 1))) :
    tailFinset π 0 = Finset.univ := by
  ext x; simp [mem_tailFinset]

/-- Increasing the index `s` shrinks `tailFinset π s`. -/
theorem tailFinset_antitone {N : ℕ} (π : Equiv.Perm (Fin N)) :
    Antitone (tailFinset π) := by
  intro s₁ s₂ hs x hx
  rw [mem_tailFinset] at hx ⊢
  exact hs.trans hx

section SubsetChain

private def extendAntitoneZero {q n : ℕ} (k : Fin (q + 1)) (t : Fin k.val → Fin n) :
    Fin q → Fin (n + 1) :=
  fun i ↦ if hi : i.val < k.val then (t ⟨i.val, hi⟩).succ else 0

private lemma card_filter_lt_fin {q : ℕ} (k : Fin (q + 1)) :
    (Finset.univ.filter fun i : Fin q ↦ i.val < k.val).card = k.val := by
  have hbij : (Finset.univ.filter fun i : Fin q ↦ i.val < k.val).card =
      (Finset.univ : Finset (Fin k.val)).card := by
    refine Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k.val))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
    intro j _
    exact ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  rw [hbij, Finset.card_fin]

private lemma card_filter_not_lt_fin {q : ℕ} (k : Fin (q + 1)) :
    (Finset.univ.filter fun i : Fin q ↦ ¬ i.val < k.val).card = q - k.val := by
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
    (fun i : Fin q ↦ i.val < k.val)
  rw [card_filter_lt_fin k, Finset.card_fin] at hadd
  omega

private lemma antitone_extendAntitoneZero {q n : ℕ} (k : Fin (q + 1))
    {t : Fin k.val → Fin n} (ht : Antitone t) :
    Antitone (extendAntitoneZero k t) := by
  intro i₁ i₂ hi
  have hival : i₁.val ≤ i₂.val := Fin.le_iff_val_le_val.mp hi
  by_cases h₁ : i₁.val < k.val <;> by_cases h₂ : i₂.val < k.val <;>
    simp only [extendAntitoneZero, h₁, h₂, ↓reduceDIte]
  · exact Fin.succ_le_succ_iff.mpr (ht (Fin.mk_le_mk.mpr hival))
  · exact Fin.zero_le (t ⟨i₁.val, h₁⟩).succ
  · exact absurd (lt_of_le_of_lt hival h₂) h₁
  · exact le_rfl

private lemma card_pos_extendAntitoneZero {q n : ℕ} (k : Fin (q + 1)) (t : Fin k.val → Fin n) :
    (Finset.univ.filter fun i : Fin q ↦ 0 < extendAntitoneZero k t i).card = k.val := by
  have hfilter : (Finset.univ.filter fun i : Fin q ↦ 0 < extendAntitoneZero k t i) =
      Finset.univ.filter fun i : Fin q ↦ i.val < k.val := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [extendAntitoneZero]
    split_ifs with hi
    · simp [hi, Fin.succ_pos]
    · simp [hi]
  rw [hfilter, card_filter_lt_fin]

private lemma sum_filter_antitone_succ {q n : ℕ} (F : (Fin q → Fin (n + 1)) → ℝ) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin q → Fin (n + 1) ↦ Antitone s), F s =
      ∑ k : Fin (q + 1),
        ∑ t ∈ Finset.univ.filter (fun t : Fin k.val → Fin n ↦ Antitone t),
          F (extendAntitoneZero k t) := by
  conv_rhs => rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ ↦ extendAntitoneZero p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, antitone_extendAntitoneZero p.1 hp.2.2⟩
  · intro p₁ _ p₂ _ heq
    have hkval : p₁.1.val = p₂.1.val := by
      rw [← card_pos_extendAntitoneZero p₁.1 p₁.2, ← card_pos_extendAntitoneZero p₂.1 p₂.2, heq]
    have hk : p₁.1 = p₂.1 := Fin.ext hkval
    rcases p₁ with ⟨k₁, t₁⟩
    rcases p₂ with ⟨k₂, t₂⟩
    dsimp only at hk heq
    subst hk
    congr 1
    funext j
    have hj : j.val < k₁.val := j.isLt
    have happly := congr_fun heq ⟨j.val, lt_of_lt_of_le hj (Nat.le_of_lt_succ k₁.isLt)⟩
    simpa only [extendAntitoneZero, hj, ↓reduceDIte, Fin.succ_inj] using happly
  · intro s hs
    have hs_anti : Antitone s := (Finset.mem_filter.mp hs).2
    let c := (Finset.univ.filter fun i : Fin q ↦ 0 < s i).card
    have hcq : c ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
    let k : Fin (q + 1) := ⟨c, Nat.lt_succ_of_le hcq⟩
    have hpos : ∀ j : Fin k.val, 0 < s ⟨j.val, lt_of_lt_of_le j.isLt hcq⟩ := fun j ↦
      (Tuple.lt_card_gt_iff_apply_gt_of_antitone hs_anti).mp j.isLt
    let t : Fin k.val → Fin n := fun j ↦
      (s ⟨j.val, lt_of_lt_of_le j.isLt hcq⟩).pred (Fin.ne_zero_of_lt (hpos j))
    have ht_anti : Antitone t := fun j₁ j₂ hj ↦ by
      have hsle := hs_anti (a := ⟨j₁.val, lt_of_lt_of_le j₁.isLt hcq⟩)
        (b := ⟨j₂.val, lt_of_lt_of_le j₂.isLt hcq⟩) (Fin.mk_le_mk.mpr hj)
      rwa [← Fin.succ_le_succ_iff, Fin.succ_pred, Fin.succ_pred]
    refine ⟨⟨k, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_anti⟩⟩, ?_⟩
    funext i
    dsimp only [extendAntitoneZero]
    split_ifs with hi
    · exact Fin.succ_pred (s i) _
    · have hnot : ¬ 0 < s i := fun hgt ↦
        hi ((Tuple.lt_card_gt_iff_apply_gt_of_antitone hs_anti).mpr hgt)
      exact le_antisymm (Fin.zero_le _) (not_lt.mp hnot)

private lemma prod_extendAntitoneZero {q n : ℕ} (k : Fin (q + 1)) (t : Fin k.val → Fin n)
    (f : Fin (n + 1) → ℝ) :
    (∏ i : Fin q, f (extendAntitoneZero k t i)) =
      f 0 ^ (q - k.val) * ∏ j : Fin k.val, f (t j).succ := by
  have hpart : (Finset.univ : Finset (Fin q)) =
      (Finset.univ.filter fun i : Fin q ↦ ¬ i.val < k.val) ∪
        (Finset.univ.filter fun i : Fin q ↦ i.val < k.val) := by
    rw [Finset.union_comm, Finset.filter_union_filter_not_eq]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin q ↦ ¬ i.val < k.val)
      (Finset.univ.filter fun i : Fin q ↦ i.val < k.val) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁ h₂
  rw [hpart, Finset.prod_union hdisj]
  congr 1
  · have hconst : ∀ i ∈ (Finset.univ.filter fun i : Fin q ↦ ¬ i.val < k.val),
        f (extendAntitoneZero k t i) = f 0 := fun i hi ↦ by
      simp [extendAntitoneZero, (Finset.mem_filter.mp hi).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_filter_not_lt_fin]
  · refine Finset.prod_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k.val))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_ ?_
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro i hi
      simp [extendAntitoneZero, (Finset.mem_filter.mp hi).2]

/-- Summing `∏ i : Fin q, x (s i)` over all antitone tuples `s : Fin q → Fin m` recovers
`completeHomogPoly m q x`. -/
theorem sum_antitone_prod_eq_completeHomogPoly (m q : ℕ) (x : Fin m → ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin q → Fin m ↦ Antitone s), ∏ i : Fin q, x (s i)) =
      completeHomogPoly m q x := by
  induction m generalizing q with
  | zero =>
    cases q with
    | zero =>
      have hsub : (Finset.univ.filter fun s : Fin 0 → Fin 0 ↦ Antitone s) = {Fin.elim0} := by
        ext s
        rw [Subsingleton.elim s Fin.elim0]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
        exact fun i ↦ i.elim0
      rw [hsub, Finset.sum_singleton, Fin.prod_univ_zero, completeHomogPoly_zero_right]
    | succ r =>
      have : IsEmpty (Fin (r + 1) → Fin 0) := ⟨fun f ↦ (f 0).elim0⟩
      simp
  | succ n ih =>
    rw [sum_filter_antitone_succ]
    conv_rhs => rw [← Fin.cons_self_tail x, completeHomogPoly_cons]
    simp_rw [prod_extendAntitoneZero, ← Finset.mul_sum,
      show ∀ k : Fin (q + 1),
          (∑ t ∈ Finset.univ.filter (fun t : Fin k.val → Fin n ↦ Antitone t),
            ∏ j : Fin k.val, x (t j).succ) = completeHomogPoly n k.val (Fin.tail x) from
        fun k ↦ ih k.val (Fin.tail x)]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ x 0 ^ (q - r) * completeHomogPoly n r (Fin.tail x)),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [show q + 1 - 1 - r = q - r by omega, show q - (q - r) = r by omega]

private def deflateFinset {n : ℕ} (p : Fin (n + 1)) (W : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun y : Fin n ↦ Equiv.swap 0 p y.succ ∈ W

private lemma subset_tailFinset_decomposeFin_succ {n : ℕ} (p : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) (t : Fin n) (W : Finset (Fin (n + 1))) :
    W ⊆ tailFinset (Equiv.Perm.decomposeFin.symm (p, e)) t.succ ↔
      p ∉ W ∧ deflateFinset p W ⊆ tailFinset e t := by
  let π := Equiv.Perm.decomposeFin.symm (p, e)
  have hπ0 : π.symm p = 0 := π.injective (by simp [π])
  have hπsucc : ∀ y : Fin n, π.symm (Equiv.swap 0 p y.succ) = (e.symm y).succ :=
    fun y ↦ π.injective (by simp [π])
  constructor
  · intro hW
    refine ⟨fun hpW ↦ ?_, fun y hy ↦ ?_⟩
    · have hmem := mem_tailFinset.mp (hW hpW)
      rw [hπ0] at hmem
      exact absurd hmem (Fin.not_le.mpr (Fin.succ_pos t))
    · have hmem := mem_tailFinset.mp (hW (Finset.mem_filter.mp hy).2)
      rw [hπsucc y, Fin.succ_le_succ_iff] at hmem
      exact mem_tailFinset.mpr hmem
  · rintro ⟨hpW, hdef⟩ x hx
    rw [mem_tailFinset]
    let z : Fin (n + 1) := Equiv.swap 0 p x
    have hxz : x = Equiv.swap 0 p z := by simp [z]
    revert hxz
    refine Fin.cases ?_ (fun y ↦ ?_) z
    · intro hxz
      rw [Equiv.swap_apply_left] at hxz
      rw [hxz] at hx
      exact absurd hx hpW
    · intro hxz
      have hy : y ∈ deflateFinset p W :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, by rwa [← hxz]⟩
      rw [hxz, hπsucc y, Fin.succ_le_succ_iff]
      exact mem_tailFinset.mp (hdef hy)

private lemma card_deflateFinset_of_notMem {n : ℕ} {p : Fin (n + 1)} {W : Finset (Fin (n + 1))}
    (hp : p ∉ W) :
    (deflateFinset p W).card = W.card := by
  refine Finset.card_bij (fun y _ ↦ Equiv.swap 0 p y.succ)
    (fun y hy ↦ (Finset.mem_filter.mp hy).2)
    (fun y₁ _ y₂ _ h ↦ Fin.succ_inj.mp ((Equiv.swap 0 p).injective h)) ?_
  intro x hx
  let z : Fin (n + 1) := Equiv.swap 0 p x
  have hxz : Equiv.swap 0 p z = x := by simp [z]
  have hz0 : z ≠ 0 := fun h0 ↦ hp (by rw [h0, Equiv.swap_apply_left] at hxz; rwa [hxz])
  exact ⟨z.pred hz0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.succ_pred, hxz, hx]⟩,
    by simp [Fin.succ_pred, hxz]⟩

private lemma deflateFinset_mono {n : ℕ} (p : Fin (n + 1)) {W₁ W₂ : Finset (Fin (n + 1))}
    (h : W₁ ⊆ W₂) :
    deflateFinset p W₁ ⊆ deflateFinset p W₂ := fun _ hy ↦
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hy).2⟩

private lemma avg_perm_succ_step {n' q : ℕ}
    {U : Fin q → Finset (Fin (n' + 1))} (hU_ne : ∀ i, (U i).Nonempty) (hU_mono : Monotone U)
    (ih : ∀ (k : ℕ) {U' : Fin k → Finset (Fin n')}, (∀ j, (U' j).Nonempty) → Monotone U' →
      (n'.factorial : ℝ)⁻¹ *
        ∑ e : Equiv.Perm (Fin n'),
          ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin n' ↦
              Antitone t ∧ ∀ j : Fin k, U' j ⊆ tailFinset e (t j)),
            ∏ j : Fin k, ((n' - (t j).val : ℕ) : ℝ)⁻¹ =
      ∏ j : Fin k, ((U' j).card : ℝ)⁻¹)
    (r : Fin q) :
    (((n' + 1).factorial : ℝ))⁻¹ *
      ∑ π : Equiv.Perm (Fin (n' + 1)),
        ∑ t ∈ Finset.univ.filter (fun t : Fin r.succ.val → Fin n' ↦ Antitone t),
          (if ∀ i : Fin q, U i ⊆ tailFinset π (extendAntitoneZero r.succ t i) then
            ∏ i : Fin q, ((n' + 1 - (extendAntitoneZero r.succ t i).val : ℕ) : ℝ)⁻¹
          else 0) =
      (((n' + 1 : ℝ))⁻¹) ^ (q - (r.val + 1)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.val < r.val + 1), ((U i).card : ℝ)⁻¹) -
      (((n' + 1 : ℝ))⁻¹) ^ (q - r.val) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.val < r.val), ((U i).card : ℝ)⁻¹) := by
  have hjq : ∀ j : Fin (r.val + 1), j.val < q := fun j ↦ lt_of_lt_of_le j.isLt r.isLt
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  have hcond : ∀ (p : Fin (n' + 1)) (e : Equiv.Perm (Fin n')) (t : Fin (r.val + 1) → Fin n'),
      (∀ i : Fin q,
        U i ⊆ tailFinset (Equiv.Perm.decomposeFin.symm (p, e))
          (extendAntitoneZero r.succ t i)) ↔
        p ∉ U r ∧ ∀ j : Fin (r.val + 1),
          deflateFinset p (U ⟨j.val, hjq j⟩) ⊆ tailFinset e (t j) := by
    intro p e t
    constructor
    · intro hall
      have hlt_all : ∀ j : Fin (r.val + 1),
          p ∉ U ⟨j.val, hjq j⟩ ∧
            deflateFinset p (U ⟨j.val, hjq j⟩) ⊆ tailFinset e (t j) := fun j ↦ by
        have hi := hall ⟨j.val, hjq j⟩
        have hjlt : j.val < r.succ.val := j.isLt
        simp only [extendAntitoneZero, hjlt, ↓reduceDIte] at hi
        exact (subset_tailFinset_decomposeFin_succ p e (t j) _).mp hi
      exact ⟨(hlt_all ⟨r.val, Nat.lt_succ_self r.val⟩).1, fun j ↦ (hlt_all j).2⟩
    · rintro ⟨hpr, hdef⟩ i
      dsimp only [extendAntitoneZero]
      split_ifs with hi
      · rw [subset_tailFinset_decomposeFin_succ]
        have hir : i ≤ r := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hi)
        exact ⟨fun hpUi ↦ hpr (hU_mono hir hpUi), hdef ⟨i.val, hi⟩⟩
      · rw [tailFinset_zero]; exact Finset.subset_univ _
  have hp_eval : ∀ p : Fin (n' + 1),
      (∑ e : Equiv.Perm (Fin n'),
        ∑ t ∈ Finset.univ.filter (fun t : Fin (r.val + 1) → Fin n' ↦ Antitone t),
          if ∀ i : Fin q,
              U i ⊆ tailFinset (Equiv.Perm.decomposeFin.symm (p, e))
                (extendAntitoneZero r.succ t i) then
            ∏ i : Fin q, ((n' + 1 - (extendAntitoneZero r.succ t i).val : ℕ) : ℝ)⁻¹
          else 0) =
      if p ∉ U r then
        (n'.factorial : ℝ) * (((n' + 1 : ℝ))⁻¹) ^ (q - (r.val + 1)) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.val < r.val + 1), ((U i).card : ℝ)⁻¹
      else 0 := by
    intro p
    simp_rw [hcond p]
    by_cases hpr : p ∈ U r
    · simp [hpr]
    · simp only [hpr, not_false_eq_true, true_and, ↓reduceIte]
      have hprod_val : ∀ t : Fin (r.val + 1) → Fin n',
          (∏ i : Fin q, ((n' + 1 - (extendAntitoneZero r.succ t i).val : ℕ) : ℝ)⁻¹) =
          (((n' + 1 : ℝ))⁻¹) ^ (q - (r.val + 1)) *
            ∏ j : Fin (r.val + 1), ((n' - (t j).val : ℕ) : ℝ)⁻¹ := fun t ↦ by
        simpa only [Fin.val_succ, Fin.val_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_one,
          Nat.succ_sub_succ_eq_sub] using
          prod_extendAntitoneZero r.succ t (fun s : Fin (n' + 1) ↦ ((n' + 1 - s.val : ℕ) : ℝ)⁻¹)
      simp_rw [hprod_val, ← Finset.sum_filter, ← Finset.mul_sum, Finset.filter_filter]
      let U' : Fin (r.val + 1) → Finset (Fin n') := fun j ↦ deflateFinset p (U ⟨j.val, hjq j⟩)
      have hU'_card : ∀ j : Fin (r.val + 1), (U' j).card = (U ⟨j.val, hjq j⟩).card := fun j ↦
        card_deflateFinset_of_notMem fun hpj ↦
          hpr (hU_mono (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp j.isLt)) hpj)
      have hU'_ne : ∀ j : Fin (r.val + 1), (U' j).Nonempty := fun j ↦ by
        rw [← Finset.card_pos, hU'_card j]; exact Finset.card_pos.mpr (hU_ne _)
      have hU'_mono : Monotone U' := fun j₁ j₂ hj ↦
        deflateFinset_mono p (hU_mono (Fin.le_iff_val_le_val.mpr hj))
      have hih := ih (r.val + 1) hU'_ne hU'_mono
      have hnfac_ne : (n'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n')
      have hsum_e := congr_arg ((n'.factorial : ℝ) * ·) hih
      rw [← mul_assoc, mul_inv_cancel₀ hnfac_ne, one_mul] at hsum_e
      change (((n' + 1 : ℝ))⁻¹) ^ (q - (r.val + 1)) *
          (∑ e : Equiv.Perm (Fin n'),
            ∑ t ∈ Finset.univ.filter (fun t : Fin (r.val + 1) → Fin n' ↦
                Antitone t ∧ ∀ j : Fin (r.val + 1), U' j ⊆ tailFinset e (t j)),
              ∏ j : Fin (r.val + 1), ((n' - (t j).val : ℕ) : ℝ)⁻¹) = _
      rw [hsum_e]
      simp_rw [hU'_card]
      have hprod_bij : (∏ j : Fin (r.val + 1), ((U ⟨j.val, hjq j⟩).card : ℝ)⁻¹) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.val < r.val + 1), ((U i).card : ℝ)⁻¹ := by
        symm
        refine Finset.prod_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (r.val + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j.val, hjq j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hprod_bij]; ring
  simp_rw [Fin.val_succ, hp_eval]
  rw [← Finset.sum_filter, Finset.sum_const]
  have hcompl_card : (Finset.univ.filter fun p : Fin (n' + 1) ↦ p ∉ U r).card =
      (n' + 1) - (U r).card := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n' + 1)))) (fun p ↦ p ∈ U r)
    have hin : (Finset.univ.filter fun p : Fin (n' + 1) ↦ p ∈ U r) = U r := by ext p; simp
    rw [hin, Finset.card_fin] at hadd; omega
  have hUr_le : (U r).card ≤ n' + 1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n' + 1))
  have hUr_pos : ((U r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hU_ne r)).ne'
  have hn1_ne : (n' + 1 : ℝ) ≠ 0 := by positivity
  have hnfac_ne : (n'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n')
  have hinsert : (Finset.univ.filter fun i : Fin q ↦ i.val < r.val + 1) =
      insert r (Finset.univ.filter fun i : Fin q ↦ i.val < r.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hr_notMem : r ∉ Finset.univ.filter (fun i : Fin q ↦ i.val < r.val) := by simp
  have hpow_split : (((n' + 1 : ℝ))⁻¹) ^ (q - r.val) =
      (((n' + 1 : ℝ))⁻¹) ^ (q - (r.val + 1)) * ((n' + 1 : ℝ))⁻¹ := by
    rw [show q - r.val = (q - (r.val + 1)) + 1 by omega, pow_succ]
  have halg : ∀ (N1 F u A P : ℝ), N1 ≠ 0 → F ≠ 0 → u ≠ 0 →
      (N1 * F)⁻¹ * ((N1 - u) * (F * A * (u⁻¹ * P))) = A * (u⁻¹ * P) - A * N1⁻¹ * P := by
    intro N1 F u A P hN1 hF hu
    field_simp
  rw [hcompl_card, nsmul_eq_mul, Nat.cast_sub hUr_le, Nat.cast_add, Nat.cast_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hinsert,
    Finset.prod_insert hr_notMem, hpow_split]
  exact halg _ _ _ _ _ hn1_ne hnfac_ne hUr_pos

end SubsetChain

/-- Order-statistics subset-chain identity: for any monotone chain `U : Fin q → Finset (Fin N)`
of nonempty subsets of `Fin N` (`1 ≤ N`), averaging `∏ i, (N - (s i).val)⁻¹` over a uniform
permutation `π` and all antitone index tuples `s` with `U i ⊆ tailFinset π (s i)` yields
`∏ i, ((U i).card : ℝ)⁻¹`. -/
theorem avg_perm_sum_antitone_tailFinset_eq_prod_card_inv {N : ℕ} (hN : 1 ≤ N) (q : ℕ)
    {U : Fin q → Finset (Fin N)} (hU_ne : ∀ i, (U i).Nonempty) (hU_mono : Monotone U) :
    ((N.factorial : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin N),
          ∑ s ∈ Finset.univ.filter
              (fun s : Fin q → Fin N ↦ Antitone s ∧ ∀ i : Fin q, U i ⊆ tailFinset π (s i)),
            ∏ i : Fin q, ((N - (s i).val : ℕ) : ℝ)⁻¹ =
      ∏ i : Fin q, ((U i).card : ℝ)⁻¹ := by
  induction N generalizing q with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hcardU : ∀ i : Fin q, (U i).card = 1 := fun i ↦ by
        have hpos : 1 ≤ (U i).card := Finset.card_pos.mpr (hU_ne i)
        have hle : (U i).card ≤ 1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 1)
        omega
      have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
        ext π; simp [Subsingleton.elim π 1]
      have hfilt : ∀ π : Equiv.Perm (Fin 1),
          (Finset.univ.filter fun s : Fin q → Fin 1 ↦
            Antitone s ∧ ∀ i : Fin q, U i ⊆ tailFinset π (s i)) = {fun _ ↦ 0} := by
        intro π
        ext s
        rw [Subsingleton.elim s (fun _ ↦ 0)]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
        exact ⟨fun _ _ _ ↦ le_rfl, fun i ↦ by rw [tailFinset_zero π]; exact Finset.subset_univ _⟩
      simp_rw [hfilt, Finset.sum_singleton, hcardU]
      rw [hperm, Finset.sum_singleton]; simp
    | succ m =>
      specialize @ih (Nat.succ_pos m)
      have hinner : ∀ π : Equiv.Perm (Fin (m + 1 + 1)),
          (∑ s ∈ Finset.univ.filter
              (fun s : Fin q → Fin (m + 1 + 1) ↦
                Antitone s ∧ ∀ i : Fin q, U i ⊆ tailFinset π (s i)),
            ∏ i : Fin q, ((m + 1 + 1 - (s i).val : ℕ) : ℝ)⁻¹) =
          ∑ k : Fin (q + 1),
            ∑ t ∈ Finset.univ.filter (fun t : Fin k.val → Fin (m + 1) ↦ Antitone t),
              if ∀ i : Fin q, U i ⊆ tailFinset π (extendAntitoneZero k t i) then
                ∏ i : Fin q, ((m + 1 + 1 - (extendAntitoneZero k t i).val : ℕ) : ℝ)⁻¹
              else 0 := fun π ↦ by
        rw [← Finset.filter_filter, Finset.sum_filter]
        exact sum_filter_antitone_succ _
      simp_rw [hinner]
      rw [Finset.sum_comm, Finset.mul_sum, Fin.sum_univ_succ]
      have hk0 : (((m + 1 + 1).factorial : ℝ))⁻¹ *
          ∑ x : Equiv.Perm (Fin (m + 1 + 1)),
            ∑ t ∈ Finset.univ.filter (fun t : Fin (0 : Fin (q + 1)).val → Fin (m + 1) ↦ Antitone t),
              (if ∀ i : Fin q, U i ⊆ tailFinset x (extendAntitoneZero 0 t i) then
                ∏ i : Fin q, ((m + 1 + 1 - (extendAntitoneZero 0 t i).val : ℕ) : ℝ)⁻¹
              else 0) = (((m + 1 + 1 : ℕ) : ℝ)⁻¹) ^ q := by
        have hsingle : ∀ x : Equiv.Perm (Fin (m + 1 + 1)),
            (∑ t ∈ Finset.univ.filter
                (fun t : Fin (0 : Fin (q + 1)).val → Fin (m + 1) ↦ Antitone t),
              if ∀ i : Fin q, U i ⊆ tailFinset x (extendAntitoneZero 0 t i) then
                ∏ i : Fin q, ((m + 1 + 1 - (extendAntitoneZero 0 t i).val : ℕ) : ℝ)⁻¹
              else 0) = (((m + 1 + 1 : ℕ) : ℝ)⁻¹) ^ q := fun x ↦ by
          let e0 : Fin (0 : Fin (q + 1)).val → Fin (m + 1) := Fin.elim0
          rw [Finset.sum_eq_single e0]
          · have hext0 : ∀ i : Fin q,
                @extendAntitoneZero q (m + 1) (0 : Fin (q + 1)) e0 i = 0 := fun _ ↦ rfl
            simp [hext0]
          · intro t _ hne
            exact absurd (funext fun i ↦ i.elim0) hne
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ i.elim0⟩) hnot
        simp_rw [hsingle]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      rw [hk0]
      let Phi : ℕ → ℝ := fun r ↦
        ((((m + 1 : ℕ) : ℝ) + 1)⁻¹) ^ (q - r) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.val < r), ((U i).card : ℝ)⁻¹
      have hsucc : ∀ r : Fin q,
          (((m + 1 + 1).factorial : ℝ))⁻¹ *
            ∑ π : Equiv.Perm (Fin (m + 1 + 1)),
              ∑ t ∈ Finset.univ.filter (fun t : Fin r.succ.val → Fin (m + 1) ↦ Antitone t),
                (if ∀ i : Fin q, U i ⊆ tailFinset π (extendAntitoneZero r.succ t i) then
                  ∏ i : Fin q, ((m + 1 + 1 - (extendAntitoneZero r.succ t i).val : ℕ) : ℝ)⁻¹
                else 0) = Phi (r.val + 1) - Phi r.val :=
        avg_perm_succ_step hU_ne hU_mono ih
      simp_rw [hsucc]
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ Phi (r + 1) - Phi r), Finset.sum_range_sub Phi q]
      have hPhi0 : Phi 0 = (((m + 1 + 1 : ℕ) : ℝ)⁻¹) ^ q := by
        simp [Phi, Nat.cast_add, Nat.cast_one]
      have hPhiq : Phi q = ∏ i : Fin q, ((U i).card : ℝ)⁻¹ := by
        have hfilt_q : (Finset.univ.filter fun i : Fin q ↦ i.val < q) = Finset.univ := by
          ext i; simp
        rw [show Phi q = ((((m + 1 : ℕ) : ℝ) + 1)⁻¹) ^ (q - q) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.val < q), ((U i).card : ℝ)⁻¹ from rfl,
          hfilt_q, Nat.sub_self, pow_zero, one_mul]
      linarith

/-- Master subset-family occupancy identity: for any finite family `E : ι → Finset (Fin N)`
of nonempty subsets of `Fin N` (`1 ≤ N`) and weights `P : ι → ℝ`, the cumulative-union
product sum over `c : Fin q → ι` equals the uniform average over `π : Equiv.Perm (Fin N)`
of `completeHomogPoly N q` evaluated at the normalized tail-contained weights. -/
theorem sum_prod_card_biUnion_inv_eq_avg_completeHomogPoly {N : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Fintype ι] {E : ι → Finset (Fin N)} (hE : ∀ e, (E e).Nonempty)
    (P : ι → ℝ) (q : ℕ) :
    (∑ c : Fin q → ι,
        ∏ i : Fin q,
          P (c i) /
            (((Finset.univ.filter fun j : Fin q ↦ j ≤ i).biUnion fun j ↦ E (c j)).card : ℝ)) =
      ((N.factorial : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin N),
          completeHomogPoly N q (fun s : Fin N ↦
            (∑ e ∈ Finset.univ.filter (fun e : ι ↦ E e ⊆ tailFinset π s), P e) /
              ((N - s.val : ℕ) : ℝ)) := by
  let U : (Fin q → ι) → Fin q → Finset (Fin N) := fun c i ↦
    (Finset.univ.filter fun j : Fin q ↦ j ≤ i).biUnion fun j ↦ E (c j)
  have hU_ne : ∀ (c : Fin q → ι) (i : Fin q), (U c i).Nonempty := fun c i ↦ by
    obtain ⟨x, hx⟩ := hE (c i)
    exact ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, hx⟩⟩
  have hU_mono : ∀ c : Fin q → ι, Monotone (U c) := fun c i₁ i₂ hi x hx ↦ by
    rw [Finset.mem_biUnion] at hx ⊢
    obtain ⟨j, hj, hxj⟩ := hx
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hi⟩, hxj⟩
  have hterm : ∀ c : Fin q → ι,
      (∏ i : Fin q, P (c i) / ((U c i).card : ℝ)) =
        ((N.factorial : ℝ))⁻¹ *
          ∑ π : Equiv.Perm (Fin N),
            ∑ s ∈ Finset.univ.filter (fun s : Fin q → Fin N ↦ Antitone s),
              if ∀ i : Fin q, U c i ⊆ tailFinset π (s i) then
                ∏ i : Fin q, P (c i) / ((N - (s i).val : ℕ) : ℝ)
              else 0 := by
    intro c
    have hsplit : (∏ i : Fin q, P (c i) / ((U c i).card : ℝ)) =
        (∏ i : Fin q, P (c i)) * ∏ i : Fin q, ((U c i).card : ℝ)⁻¹ := by
      simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]
    rw [hsplit, ← avg_perm_sum_antitone_tailFinset_eq_prod_card_inv hN q (hU_ne c) (hU_mono c),
      ← mul_assoc, mul_comm (∏ i : Fin q, P (c i)), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [← Finset.filter_filter, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hsub
    · simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]
    · simp
  change (∑ c : Fin q → ι, ∏ i : Fin q, P (c i) / ((U c i).card : ℝ)) = _
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Finset.sum_comm, ← sum_antitone_prod_eq_completeHomogPoly]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_anti : Antitone s := (Finset.mem_filter.mp hs).2
  have hdecouple : ∀ c : Fin q → ι,
      (∀ i : Fin q, U c i ⊆ tailFinset π (s i)) ↔
        ∀ i : Fin q, E (c i) ⊆ tailFinset π (s i) := fun c ↦
    ⟨fun hall i x hx ↦ hall i (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, hx⟩),
      fun hall i x hx ↦ by
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
        exact tailFinset_antitone π (hs_anti (Finset.mem_filter.mp hj).2) (hall j hxj)⟩
  simp_rw [hdecouple]
  have hprod_ite : ∀ c : Fin q → ι,
      (if ∀ i : Fin q, E (c i) ⊆ tailFinset π (s i) then
        ∏ i : Fin q, P (c i) / ((N - (s i).val : ℕ) : ℝ)
      else 0) =
      ∏ i : Fin q,
        if E (c i) ⊆ tailFinset π (s i) then P (c i) / ((N - (s i).val : ℕ) : ℝ) else 0 := by
    intro c
    by_cases h : ∀ i : Fin q, E (c i) ⊆ tailFinset π (s i)
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  simp_rw [hprod_ite]
  rw [← Fintype.prod_sum (fun (i : Fin q) (e : ι) ↦
    if E e ⊆ tailFinset π (s i) then P e / ((N - (s i).val : ℕ) : ℝ) else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_div]

/-! ### 4. Convexity of `completeHomogPoly` on the nonnegative orthant -/

section Convexity

open MeasureTheory Set

private noncomputable def iterExpMoment : (m : ℕ) → ((Fin m → ℝ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | m + 1, F =>
      ∫ w in Ioi (0 : ℝ), iterExpMoment m (fun ws ↦ F (Fin.snoc ws w)) * Real.exp (-w)

private def IsExpIntegrable : (m : ℕ) → ((Fin m → ℝ) → ℝ) → Prop
  | 0, _ => True
  | m + 1, F =>
      (∀ w > (0 : ℝ), IsExpIntegrable m (fun ws ↦ F (Fin.snoc ws w))) ∧
        IntegrableOn
          (fun w ↦ iterExpMoment m (fun ws ↦ F (Fin.snoc ws w)) * Real.exp (-w))
          (Ioi (0 : ℝ))

private lemma iterExpMoment_zero_fun (m : ℕ) : iterExpMoment m (fun _ ↦ 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [iterExpMoment, ih]

private lemma isExpIntegrable_zero (m : ℕ) : IsExpIntegrable m (fun _ ↦ 0) := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨fun _ _ ↦ ih, by simp [iterExpMoment_zero_fun]⟩

private lemma iterExpMoment_const_mul (m : ℕ) (a : ℝ) (F : (Fin m → ℝ) → ℝ) :
    iterExpMoment m (fun ws ↦ a * F ws) = a * iterExpMoment m F := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iterExpMoment, ih]
    simp_rw [mul_assoc]
    exact integral_const_mul a _

private lemma isExpIntegrable_const_mul {m : ℕ} (a : ℝ) {F : (Fin m → ℝ) → ℝ}
    (hF : IsExpIntegrable m F) :
    IsExpIntegrable m (fun ws ↦ a * F ws) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine ⟨fun w hw ↦ ih (hF.1 w hw), ?_⟩
    simp_rw [iterExpMoment_const_mul, mul_assoc]
    exact hF.2.const_mul a

private lemma iterExpMoment_add_and_integrable {m : ℕ} {F G : (Fin m → ℝ) → ℝ}
    (hF : IsExpIntegrable m F) (hG : IsExpIntegrable m G) :
    iterExpMoment m (fun ws ↦ F ws + G ws) = iterExpMoment m F + iterExpMoment m G ∧
      IsExpIntegrable m (fun ws ↦ F ws + G ws) := by
  induction m with
  | zero => exact ⟨rfl, trivial⟩
  | succ m ih =>
    have hpt : ∀ w ∈ Ioi (0 : ℝ),
        iterExpMoment m (fun ws ↦ F (Fin.snoc ws w) + G (Fin.snoc ws w)) * Real.exp (-w) =
          iterExpMoment m (fun ws ↦ F (Fin.snoc ws w)) * Real.exp (-w) +
            iterExpMoment m (fun ws ↦ G (Fin.snoc ws w)) * Real.exp (-w) := fun w hw ↦ by
      rw [(ih (hF.1 w hw) (hG.1 w hw)).1, add_mul]
    refine ⟨?_, ⟨fun w hw ↦ (ih (hF.1 w hw) (hG.1 w hw)).2,
      (hF.2.add hG.2).congr_fun (fun w hw ↦ (hpt w hw).symm) measurableSet_Ioi⟩⟩
    simp only [iterExpMoment]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hF.2 hG.2]

private lemma iterExpMoment_finset_sum {ι : Type*} (s : Finset ι) (m : ℕ)
    (F : ι → (Fin m → ℝ) → ℝ) (hF : ∀ i ∈ s, IsExpIntegrable m (F i)) :
    iterExpMoment m (fun ws ↦ ∑ i ∈ s, F i ws) = ∑ i ∈ s, iterExpMoment m (F i) ∧
      IsExpIntegrable m (fun ws ↦ ∑ i ∈ s, F i ws) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using ⟨iterExpMoment_zero_fun m, isExpIntegrable_zero m⟩
  | insert a s ha ih =>
    have haF := hF a (Finset.mem_insert_self a s)
    have hsF := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hadd := iterExpMoment_add_and_integrable haF hsF.2
    simp_rw [Finset.sum_insert ha]
    exact ⟨hadd.1.trans (by rw [hsF.1]), hadd.2⟩

private lemma iterExpMoment_mono {m : ℕ} {F G : (Fin m → ℝ) → ℝ}
    (hF : IsExpIntegrable m F) (hG : IsExpIntegrable m G)
    (hle : ∀ ws, (∀ i, 0 < ws i) → F ws ≤ G ws) :
    iterExpMoment m F ≤ iterExpMoment m G := by
  induction m with
  | zero => exact hle Fin.elim0 fun i ↦ i.elim0
  | succ m ih =>
    simp only [iterExpMoment]
    refine setIntegral_mono_on hF.2 hG.2 measurableSet_Ioi fun w hw ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-w)).le
    refine ih (hF.1 w hw) (hG.1 w hw) fun ws hws ↦ hle (Fin.snoc ws w) fun i ↦ ?_
    exact Fin.lastCases (by simpa using hw) (fun j ↦ by simpa using hws j) i

private lemma integrableOn_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun w : ℝ ↦ w ^ k * Real.exp (-w)) (Ioi (0 : ℝ)) := by
  refine (Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (k : ℝ) + 1)).congr_fun ?_
    measurableSet_Ioi
  intro w _
  dsimp only
  rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]

private lemma integral_pow_mul_exp_neg (k : ℕ) :
    (∫ w in Ioi (0 : ℝ), w ^ k * Real.exp (-w)) = (k.factorial : ℝ) := by
  have hcongr : ∫ w in Ioi (0 : ℝ), w ^ k * Real.exp (-w) =
      ∫ w in Ioi (0 : ℝ), Real.exp (-w) * w ^ (((k : ℝ) + 1) - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  rw [hcongr, ← Real.Gamma_eq_integral (by positivity), Real.Gamma_nat_eq_factorial]

private lemma snoc_monomial_eq {m : ℕ} (c : Fin (m + 1) → ℕ) (w : ℝ) :
    (fun ws : Fin m → ℝ ↦ ∏ i : Fin (m + 1), (Fin.snoc ws w : Fin (m + 1) → ℝ) i ^ c i) =
      fun ws ↦ w ^ c (Fin.last m) * ∏ i : Fin m, ws i ^ c i.castSucc := by
  ext ws
  rw [Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]
  simp [Fin.snoc_castSucc]

private lemma iterExpMoment_monomial (m : ℕ) (c : Fin m → ℕ) :
    iterExpMoment m (fun ws ↦ ∏ i : Fin m, ws i ^ c i) =
      ∏ i : Fin m, ((c i).factorial : ℝ) := by
  induction m with
  | zero => simp [iterExpMoment]
  | succ m ih =>
    simp only [iterExpMoment, snoc_monomial_eq, iterExpMoment_const_mul, ih]
    have hpull : (fun w : ℝ ↦
        (w ^ c (Fin.last m) * ∏ i : Fin m, ((c i.castSucc).factorial : ℝ)) * Real.exp (-w)) =
        fun w ↦ (∏ i : Fin m, ((c i.castSucc).factorial : ℝ)) *
          (w ^ c (Fin.last m) * Real.exp (-w)) := by ext w; ring
    rw [hpull, integral_const_mul, integral_pow_mul_exp_neg, Fin.prod_univ_castSucc]

private lemma isExpIntegrable_monomial (m : ℕ) (c : Fin m → ℕ) :
    IsExpIntegrable m (fun ws ↦ ∏ i : Fin m, ws i ^ c i) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    refine ⟨fun w _ ↦ ?_, ?_⟩
    · rw [snoc_monomial_eq]
      exact isExpIntegrable_const_mul _ (ih _)
    · simp only [snoc_monomial_eq, iterExpMoment_const_mul, iterExpMoment_monomial]
      have hfn : (fun w : ℝ ↦
          (w ^ c (Fin.last m) * ∏ i : Fin m, ((c i.castSucc).factorial : ℝ)) * Real.exp (-w)) =
          fun w ↦ (∏ i : Fin m, ((c i.castSucc).factorial : ℝ)) *
            (w ^ c (Fin.last m) * Real.exp (-w)) := by ext w; ring
      rw [hfn]
      exact (integrableOn_pow_mul_exp_neg (c (Fin.last m))).const_mul _

private lemma iterExpMoment_linear_pow (m q : ℕ) (x : Fin m → ℝ) :
    iterExpMoment m (fun ws ↦ (∑ i : Fin m, x i * ws i) ^ q) =
      (q.factorial : ℝ) * completeHomogPoly m q x ∧
      IsExpIntegrable m (fun ws ↦ (∑ i : Fin m, x i * ws i) ^ q) := by
  have hexpand : (fun ws : Fin m → ℝ ↦ (∑ i : Fin m, x i * ws i) ^ q) =
      fun ws ↦ ∑ c ∈ Finset.piAntidiag Finset.univ q,
        ((Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin m, x i ^ c i) *
          ∏ i : Fin m, ws i ^ c i := by
    ext ws
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    exact Finset.sum_congr rfl fun c _ ↦ by simp_rw [mul_pow, Finset.prod_mul_distrib, mul_assoc]
  rw [hexpand]
  have hsum := iterExpMoment_finset_sum (Finset.piAntidiag Finset.univ q) m
    (fun c ws ↦ ((Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin m, x i ^ c i) *
      ∏ i : Fin m, ws i ^ c i)
    (fun c _ ↦ isExpIntegrable_const_mul _ (isExpIntegrable_monomial m c))
  refine ⟨hsum.1.trans ?_, hsum.2⟩
  rw [completeHomogPoly_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_piAntidiag] at hc
  rw [iterExpMoment_const_mul, iterExpMoment_monomial]
  have hmulti : (Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin m, ((c i).factorial : ℝ) =
      (q.factorial : ℝ) := by
    rw [← hc.1]
    exact_mod_cast (mul_comm _ _).trans (Nat.multinomial_spec Finset.univ c)
  calc
    ((Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin m, x i ^ c i) *
        ∏ i : Fin m, ((c i).factorial : ℝ)
        = ((Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin m, ((c i).factorial : ℝ)) *
            ∏ i : Fin m, x i ^ c i := by ring
    _ = (q.factorial : ℝ) * ∏ i : Fin m, x i ^ c i := by rw [hmulti]

end Convexity

/-- Complete homogeneous symmetric polynomials are convex on the nonnegative orthant
`{x : Fin m → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem convexOn_completeHomogPoly (m q : ℕ) :
    ConvexOn ℝ {x : Fin m → ℝ | ∀ i, 0 ≤ x i} (completeHomogPoly m q) := by
  refine ⟨fun x hx y hy a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), ?_⟩
  intro x hx y hy a b ha hb hab
  have hcomb := iterExpMoment_linear_pow m q (a • x + b • y)
  have hx_mom := iterExpMoment_linear_pow m q x
  have hy_mom := iterExpMoment_linear_pow m q y
  have hrhs := iterExpMoment_add_and_integrable
    (isExpIntegrable_const_mul a hx_mom.2) (isExpIntegrable_const_mul b hy_mom.2)
  have hmono : iterExpMoment m (fun ws ↦ (∑ i : Fin m, (a • x + b • y) i * ws i) ^ q) ≤
      iterExpMoment m
        (fun ws ↦ a * (∑ i : Fin m, x i * ws i) ^ q + b * (∑ i : Fin m, y i * ws i) ^ q) := by
    refine iterExpMoment_mono hcomb.2 hrhs.2 fun ws hws ↦ ?_
    have hu : 0 ≤ ∑ i : Fin m, x i * ws i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hws i).le
    have hv : 0 ≤ ∑ i : Fin m, y i * ws i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hws i).le
    have hlin : (∑ i : Fin m, (a • x + b • y) i * ws i) =
        a * (∑ i : Fin m, x i * ws i) + b * (∑ i : Fin m, y i * ws i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlin]
    exact (convexOn_pow q).2 hu hv ha hb hab
  rw [hcomb.1, hrhs.1, iterExpMoment_const_mul, iterExpMoment_const_mul,
    hx_mom.1, hy_mom.1] at hmono
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (Nat.factorial_pos q))
  simpa [smul_eq_mul, mul_add, mul_left_comm] using hmono


end Papers.arxiv_2111_05777
