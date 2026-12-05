module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jaroslaw Grytczuk, Andrzej
   Rucinski, "Multiple twins in permutations", arXiv:2107.06974,
   https://arxiv.org/abs/2107.06974. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Monotone.ErdosSzekeres
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_06974.Defs

import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find

/-!
# Bukh–Zhou Common Subsequence Lemma and Erdős–Szekeres Baseline Bounds

Formalizes:
1. **Lemma 2.1 (`lemma_bukh_zhou`, Theorem 24 in Bukh–Zhou)**: among any $2r - 1$ permutations
   of $[m]$ ($r \ge 2$), there exist $r$ permutations sharing a common subsequence of length at
   least $m^{1/R}$, where $R = \binom{2r-1}{r}$.
2. **Erdős–Szekeres baseline bounds** from Sections 1 and 4:
   $t^{(r)}(n) = \Omega(\sqrt{n})$ and $s(n) = \Omega(\sqrt{n})$.

## Main declarations

- `Papers.arxiv_2107_06974.IsCommonSubseq`: predicate that a sequence `x : Fin k → α` is a
  common subsequence of a family of permutations indexed by `J`.
- `Papers.arxiv_2107_06974.lemma_bukh_zhou`: Bukh–Zhou $m^{1/R}$ common-subsequence theorem
  for $2r - 1$ permutations.
- `Papers.arxiv_2107_06974.erdos_szekeres_twinLength`: explicit Erdős–Szekeres lower bound
  `n ≤ r ^ 2 * (minTwinLength r n + 1) ^ 2` (hence $t^{(r)}(n) = \Omega(\sqrt{n})$).
- `Papers.arxiv_2107_06974.erdos_szekeres_squareNumber`: explicit repeated Erdős–Szekeres
  lower bound `n ≤ 3 * (minSquareNumber n + 1) ^ 2` (hence $s(n) = \Omega(\sqrt{n})$).

## Source correspondence

Source file: `main.tex`:
- `lemma_bukh_zhou`: Lemma 2.1 (Theorem 24 in Bukh–Zhou, Section 2.1).
- `erdos_szekeres_twinLength`: Erdős–Szekeres baseline bound for $t^{(r)}(n)$ (Section 1).
- `erdos_szekeres_squareNumber`: repeated Erdős–Szekeres bound for $s(n)$ (Section 4).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_06974

section BukhZhou

/-- A sequence `x : Fin k → Fin m` is a common subsequence of the permutations `σ j` for `j ∈ J`
if for every `j ∈ J`, the positions `(σ j).symm (x u)` strictly increase with `u : Fin k`. -/
def IsCommonSubseq {m k t : ℕ} (σ : Fin t → Equiv.Perm (Fin m)) (J : Finset (Fin t))
    (x : Fin k → Fin m) : Prop :=
  ∀ j ∈ J, StrictMono (fun u : Fin k ↦ (σ j).symm (x u))

theorem isCommonSubseq_def {m k t : ℕ} (σ : Fin t → Equiv.Perm (Fin m)) (J : Finset (Fin t))
    (x : Fin k → Fin m) :
    IsCommonSubseq σ J x ↔ ∀ j ∈ J, StrictMono (fun u : Fin k ↦ (σ j).symm (x u)) :=
  Iff.rfl

private def HasCommonEnd {m t : ℕ} (σ : Fin t → Equiv.Perm (Fin m)) (J : Finset (Fin t))
    (x : Fin m) (k : ℕ) : Prop :=
  ∃ l : List (Fin m), l.length = k ∧ l.getLast? = some x ∧
    ∀ j ∈ J, (l.map (σ j).symm).SortedLT

private lemma hasCommonEnd_one {m t : ℕ} (σ : Fin t → Equiv.Perm (Fin m)) (J : Finset (Fin t))
    (x : Fin m) : HasCommonEnd σ J x 1 :=
  ⟨[x], rfl, rfl, fun _ _ ↦ by simp [List.sortedLT_iff_pairwise]⟩

private lemma hasCommonEnd_le {m t : ℕ} (σ : Fin t → Equiv.Perm (Fin m)) {J : Finset (Fin t)}
    (hJ : J.Nonempty) (x : Fin m) {k : ℕ} (h : HasCommonEnd σ J x k) : k ≤ m := by
  obtain ⟨l, hlen, -, hsort⟩ := h
  obtain ⟨j₀, hj₀⟩ := hJ
  have hnodup : (l.map (σ j₀).symm).Nodup := (hsort j₀ hj₀).nodup
  have hlnodup : l.Nodup := List.Nodup.of_map _ hnodup
  have hsub : l.toFinset.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ l.toFinset
  rw [List.toFinset_card_of_nodup hlnodup, hlen] at hsub
  exact hsub

private noncomputable def maxEndLen {m t : ℕ} (σ : Fin t → Equiv.Perm (Fin m))
    (J : Finset (Fin t)) (x : Fin m) : ℕ :=
  by classical exact Nat.findGreatest (HasCommonEnd σ J x) m

private lemma one_le_maxEndLen {m t : ℕ} (hm : 0 < m) (σ : Fin t → Equiv.Perm (Fin m))
    (J : Finset (Fin t)) (x : Fin m) : 1 ≤ maxEndLen σ J x := by
  classical
  exact Nat.le_findGreatest hm (hasCommonEnd_one σ J x)

private lemma maxEndLen_spec {m t : ℕ} (hm : 0 < m) (σ : Fin t → Equiv.Perm (Fin m))
    (J : Finset (Fin t)) (x : Fin m) : HasCommonEnd σ J x (maxEndLen σ J x) := by
  classical
  exact Nat.findGreatest_spec (P := HasCommonEnd σ J x) (Nat.succ_le_of_lt hm)
    (hasCommonEnd_one σ J x)

private lemma maxEndLen_lt_of_forall_lt {m t : ℕ} (hm : 0 < m) (σ : Fin t → Equiv.Perm (Fin m))
    {J : Finset (Fin t)} (hJ : J.Nonempty) {x y : Fin m}
    (hxy : ∀ j ∈ J, (σ j).symm x < (σ j).symm y) :
    maxEndLen σ J x < maxEndLen σ J y := by
  classical
  obtain ⟨l, hlen, hlast, hsort⟩ := maxEndLen_spec hm σ J x
  have hl_ne : l ≠ [] := by
    intro hnil
    simp [hnil] at hlast
  have hsorted_app : ∀ j ∈ J, ((l ++ [y]).map (σ j).symm).SortedLT := by
    intro j hj
    have hsj := hsort j hj
    rw [List.map_append, List.map_singleton, List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨hsj.pairwise, List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    rw [List.mem_map] at ha
    obtain ⟨z, hz, rfl⟩ := ha
    have hz_le : (σ j).symm z ≤ (σ j).symm x := by
      have hpw := hsj.pairwise
      obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp hz
      have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hl_ne
      have hx' : l[l.length - 1] = x := by
        have hgl := List.getLast?_eq_some_iff.mp hlast
        obtain ⟨xs, hxs⟩ := hgl
        simp [hxs]
      by_cases hilast : i = l.length - 1
      · subst hilast
        rw [← hzi, hx']
      · have hil : i < l.length - 1 := by omega
        have hrel := List.pairwise_iff_getElem.mp hpw i (l.length - 1)
          (by simpa using hi) (by simpa using Nat.sub_lt hlen_pos Nat.one_pos) hil
        simp only [List.getElem_map] at hrel
        rw [hzi, hx'] at hrel
        exact hrel.le
    exact lt_of_le_of_lt hz_le (hxy j hj)
  have hce : HasCommonEnd σ J y (maxEndLen σ J x + 1) :=
    ⟨l ++ [y], by simp [hlen], by simp, hsorted_app⟩
  have hle : maxEndLen σ J x + 1 ≤ m := hasCommonEnd_le σ hJ y hce
  exact Nat.lt_of_succ_le (Nat.le_findGreatest hle hce)

private lemma isCommonSubseq_of_hasCommonEnd {m t : ℕ} (σ : Fin t → Equiv.Perm (Fin m))
    {J : Finset (Fin t)} (hJ : J.Nonempty) (x : Fin m) {k : ℕ} (h : HasCommonEnd σ J x k) :
    ∃ s : Fin k → Fin m, Function.Injective s ∧ IsCommonSubseq σ J s := by
  obtain ⟨l, hlen, -, hsort⟩ := h
  obtain ⟨j₀, hj₀⟩ := hJ
  have hpw₀ := (hsort j₀ hj₀).pairwise
  have hnodup : l.Nodup := List.Nodup.of_map _ hpw₀.nodup
  let s : Fin k → Fin m := fun i ↦ l[i.val]'(by omega)
  refine ⟨s, ?_, fun j hj a b hab ↦ ?_⟩
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  · have hpw := (hsort j hj).pairwise
    have ha' : a.val < (List.map (⇑(σ j).symm) l).length := by simp [hlen]
    have hb' : b.val < (List.map (⇑(σ j).symm) l).length := by simp [hlen]
    simpa [s] using List.pairwise_iff_getElem.mp hpw a.val b.val ha' hb' (Fin.lt_def.mp hab)

/-- Bukh–Zhou common-subsequence bound: for every `r ≥ 1`, among any `2 * r - 1` permutations of
`Fin m`, there exist `r` permutations sharing a common subsequence of length `k` with
`m ≤ k ^ R` (hence `(m : ℝ) ^ (1 / R : ℝ) ≤ k`), where `R = choose (2 * r - 1) r`. -/
theorem lemma_bukh_zhou {r m : ℕ} (hr : 1 ≤ r) (σ : Fin (2 * r - 1) → Equiv.Perm (Fin m)) :
    let R := Nat.choose (2 * r - 1) r
    ∃ (J : Finset (Fin (2 * r - 1))) (k : ℕ) (s : Fin k → Fin m),
      J.card = r ∧ Function.Injective s ∧ IsCommonSubseq σ J s ∧
        m ≤ k ^ R ∧ (m : ℝ) ^ ((1 : ℝ) / (R : ℝ)) ≤ (k : ℝ) := by
  classical
  intro R
  by_cases hm : m = 0
  · subst hm
    have hR : 0 < R := Nat.choose_pos (by omega)
    have hruniv : r ≤ (Finset.univ : Finset (Fin (2 * r - 1))).card := by
      simp [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq hruniv
    refine ⟨J, 0, Fin.elim0, hJ, fun a ↦ a.elim0, fun _ _ a ↦ a.elim0, Nat.zero_le _, ?_⟩
    simp [hR.ne']
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  let ℱ : Finset (Finset (Fin (2 * r - 1))) :=
    Finset.powersetCard r (Finset.univ : Finset (Fin (2 * r - 1)))
  have hℱ_card : ℱ.card = R := by
    simp [ℱ, R, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hℱ_ne : ℱ.Nonempty := by
    rw [← Finset.card_pos, hℱ_card]
    exact Nat.choose_pos (by omega)
  let pairs : Finset (Finset (Fin (2 * r - 1)) × Fin m) := ℱ ×ˢ Finset.univ
  have hpairs_ne : pairs.Nonempty := hℱ_ne.product ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let k : ℕ := pairs.sup (fun p ↦ maxEndLen σ p.1 p.2)
  obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := Finset.exists_mem_eq_sup pairs hpairs_ne
    (fun p ↦ maxEndLen σ p.1 p.2)
  have hk_eq : k = maxEndLen σ p₀.1 p₀.2 := hp₀_eq
  have hp₀_card : p₀.1.card = r := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₀_mem).1).2
  have hp₀_ne : p₀.1.Nonempty := Finset.card_pos.mp (hp₀_card.symm ▸ hr)
  have hk_pos : 0 < k := by
    rw [hk_eq]
    exact lt_of_lt_of_le Nat.zero_lt_one (one_le_maxEndLen hm_pos σ p₀.1 p₀.2)
  obtain ⟨s, hs_inj, hs_sub⟩ :=
    isCommonSubseq_of_hasCommonEnd σ hp₀_ne p₀.2 (hk_eq ▸ maxEndLen_spec hm_pos σ p₀.1 p₀.2)
  have hm_le : m ≤ k ^ R := by
    let f : Fin m → (ℱ → Fin k) := fun x J ↦
      ⟨maxEndLen σ J.1 x - 1, by
        have h1 : 1 ≤ maxEndLen σ J.1 x := one_le_maxEndLen hm_pos σ J.1 x
        have h2 : maxEndLen σ J.1 x ≤ k := by
          change maxEndLen σ J.1 x ≤ pairs.sup (fun p ↦ maxEndLen σ p.1 p.2)
          have hmem : (J.1, x) ∈ pairs := Finset.mem_product.mpr ⟨J.2, Finset.mem_univ x⟩
          exact Finset.le_sup (f := fun p : Finset (Fin (2 * r - 1)) × Fin m ↦
            maxEndLen σ p.1 p.2) hmem
        omega⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      let A := Finset.univ.filter (fun j : Fin (2 * r - 1) ↦ (σ j).symm x < (σ j).symm y)
      let B := Finset.univ.filter (fun j : Fin (2 * r - 1) ↦ (σ j).symm y < (σ j).symm x)
      have hAB : A ∪ B = Finset.univ := by
        ext j
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        exact lt_or_gt_of_ne ((σ j).symm.injective.ne hne)
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro j hA hB
        simp only [A, B, Finset.mem_filter] at hA hB
        exact lt_asymm hA.2 hB.2
      have hsum : A.card + B.card = 2 * r - 1 := by
        rw [← Finset.card_union_of_disjoint hdisj, hAB, Finset.card_univ, Fintype.card_fin]
      have hge : r ≤ A.card ∨ r ≤ B.card := by omega
      rcases hge with hA | hB
      · obtain ⟨J, hJA, hJr⟩ := Finset.exists_subset_card_eq hA
        have hJ_mem : J ∈ ℱ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJr⟩
        have hJ_ne : J.Nonempty := Finset.card_pos.mp (hJr.symm ▸ hr)
        have hlt := maxEndLen_lt_of_forall_lt hm_pos σ hJ_ne fun j hj ↦
          (Finset.mem_filter.mp (hJA hj)).2
        have h1 : 1 ≤ maxEndLen σ J x := one_le_maxEndLen hm_pos σ J x
        have h2 : 1 ≤ maxEndLen σ J y := one_le_maxEndLen hm_pos σ J y
        have hval := congrArg Fin.val (congrFun hxy ⟨J, hJ_mem⟩)
        dsimp [f] at hval
        omega
      · obtain ⟨J, hJB, hJr⟩ := Finset.exists_subset_card_eq hB
        have hJ_mem : J ∈ ℱ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJr⟩
        have hJ_ne : J.Nonempty := Finset.card_pos.mp (hJr.symm ▸ hr)
        have hlt := maxEndLen_lt_of_forall_lt hm_pos σ hJ_ne fun j hj ↦
          (Finset.mem_filter.mp (hJB hj)).2
        have h1 : 1 ≤ maxEndLen σ J x := one_le_maxEndLen hm_pos σ J x
        have h2 : 1 ≤ maxEndLen σ J y := one_le_maxEndLen hm_pos σ J y
        have hval := congrArg Fin.val (congrFun hxy ⟨J, hJ_mem⟩)
        dsimp [f] at hval
        omega
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hℱ_card] using hcard
  have hrpow : (m : ℝ) ^ ((1 : ℝ) / (R : ℝ)) ≤ (k : ℝ) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmR : ((m : ℝ)) ≤ (k : ℝ) ^ (R : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hm_le
    calc
      (m : ℝ) ^ ((1 : ℝ) / (R : ℝ))
          ≤ ((k : ℝ) ^ (R : ℝ)) ^ ((1 : ℝ) / (R : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg m) hmR (by positivity)
      _ = (k : ℝ) ^ ((R : ℝ) * ((1 : ℝ) / (R : ℝ))) :=
            (Real.rpow_mul (Nat.cast_nonneg k) _ _).symm
      _ = (k : ℝ) := by
            rw [mul_one_div_cancel hR_pos.ne', Real.rpow_one]
  exact ⟨p₀.1, k, s, hp₀_card, hs_inj, hs_sub, hm_le, hrpow⟩

end BukhZhou

section ErdosSzekeresBaselines

private lemma containsRTwins_of_monotone_blocks {n r k : ℕ} {α : Type*} [LinearOrder α]
    {π : Fin n → α} (g : Fin (r * k) ↪o Fin n)
    (hmono : StrictMono (π ∘ g) ∨ StrictAnti (π ∘ g)) :
    ContainsRTwins π r k := by
  let emb (j : Fin r) : Fin k ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun i ↦ g ⟨j.val * k + i.val, by
      have hj : j.val < r := j.isLt
      have hi : i.val < k := i.isLt
      nlinarith⟩) fun a b hab ↦ by
      refine g.strictMono ?_
      simp [Fin.lt_def, Fin.lt_def.mp hab]
  refine ⟨emb, fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ a b ↦ ?_⟩
  · change Disjoint (Set.range (emb j₁)) (Set.range (emb j₂))
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    have hval := congrArg Fin.val (g.injective hb)
    dsimp [emb] at hval
    have ha : a.val < k := a.isLt
    have hb' : b.val < k := b.isLt
    have hjne : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hjne with hlt | hlt
    · have : j₁.val * k + a.val < j₂.val * k + b.val := by nlinarith
      omega
    · have : j₂.val * k + b.val < j₁.val * k + a.val := by nlinarith
      omega
  · rcases hmono with hsm | hsa
    · have h1 := hsm.lt_iff_lt (a := ⟨j₁.val * k + a.val, by nlinarith [j₁.isLt, a.isLt]⟩)
        (b := ⟨j₁.val * k + b.val, by nlinarith [j₁.isLt, b.isLt]⟩)
      have h2 := hsm.lt_iff_lt (a := ⟨j₂.val * k + a.val, by nlinarith [j₂.isLt, a.isLt]⟩)
        (b := ⟨j₂.val * k + b.val, by nlinarith [j₂.isLt, b.isLt]⟩)
      have hcmp :
          (⟨j₁.val * k + a.val, by nlinarith [j₁.isLt, a.isLt]⟩ : Fin (r * k)) <
            ⟨j₁.val * k + b.val, by nlinarith [j₁.isLt, b.isLt]⟩ ↔
          (⟨j₂.val * k + a.val, by nlinarith [j₂.isLt, a.isLt]⟩ : Fin (r * k)) <
            ⟨j₂.val * k + b.val, by nlinarith [j₂.isLt, b.isLt]⟩ := by
        simp only [Fin.lt_def, Nat.add_lt_add_iff_left]
      exact h1.trans (hcmp.trans h2.symm)
    · have h1 := hsa.lt_iff_gt (a := ⟨j₁.val * k + a.val, by nlinarith [j₁.isLt, a.isLt]⟩)
        (b := ⟨j₁.val * k + b.val, by nlinarith [j₁.isLt, b.isLt]⟩)
      have h2 := hsa.lt_iff_gt (a := ⟨j₂.val * k + a.val, by nlinarith [j₂.isLt, a.isLt]⟩)
        (b := ⟨j₂.val * k + b.val, by nlinarith [j₂.isLt, b.isLt]⟩)
      have hcmp :
          (⟨j₁.val * k + b.val, by nlinarith [j₁.isLt, b.isLt]⟩ : Fin (r * k)) <
            ⟨j₁.val * k + a.val, by nlinarith [j₁.isLt, a.isLt]⟩ ↔
          (⟨j₂.val * k + b.val, by nlinarith [j₂.isLt, b.isLt]⟩ : Fin (r * k)) <
            ⟨j₂.val * k + a.val, by nlinarith [j₂.isLt, a.isLt]⟩ := by
        simp only [Fin.lt_def, Nat.add_lt_add_iff_left]
      exact h1.trans (hcmp.trans h2.symm)

/-- Explicit Erdős–Szekeres baseline bound: for every `r ≥ 1` and `n : ℕ`,
`n ≤ r ^ 2 * (minTwinLength r n + 1) ^ 2` (so $t^{(r)}(n) = \Omega(\sqrt{n})$). -/
theorem erdos_szekeres_twinLength (r n : ℕ) (hr : 1 ≤ r) :
    n ≤ r ^ 2 * (minTwinLength r n + 1) ^ 2 := by
  by_contra hlt
  push Not at hlt
  set k := minTwinLength r n + 1
  have hsq : (r * k - 1) ^ 2 + 1 ≤ n := by
    have h1 : (r * k - 1) ^ 2 ≤ (r * k) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ 1) 2
    have h2 : (r * k) ^ 2 = r ^ 2 * k ^ 2 := by ring
    omega
  have hall : ∀ σ : Equiv.Perm (Fin n), ContainsRTwins σ r k := fun σ ↦ by
    rcases exists_strictMono_or_strictAnti_of_sq_le_of_injective hsq σ.injective with
      ⟨g, hg⟩ | ⟨h, hh⟩
    · exact containsRTwins_of_monotone_blocks g (Or.inl hg)
    · exact containsRTwins_of_monotone_blocks h (Or.inr hh)
  have hle : k ≤ minTwinLength r n := (le_minTwinLength_iff hr).mpr hall
  omega

private lemma exists_disjoint_monotone_subseqs {t r m : ℕ} {α : Type*} [LinearOrder α]
    (ht : 1 ≤ t) (hm : (t - 1) * r + (r - 1) ^ 2 + 1 ≤ m)
    {f : Fin m → α} (hf : Function.Injective f) :
    ∃ e : Fin t → (Fin r ↪o Fin m),
      (Pairwise fun j₁ j₂ ↦ Disjoint (Set.range (e j₁)) (Set.range (e j₂))) ∧
        ∀ j : Fin t, StrictMono (f ∘ e j) ∨ StrictAnti (f ∘ e j) := by
  induction t generalizing m with
  | zero => exact absurd ht (by omega)
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hsq : (r - 1) ^ 2 + 1 ≤ m := by simpa using hm
      rcases exists_strictMono_or_strictAnti_of_sq_le_of_injective hsq hf with
        ⟨g, hg⟩ | ⟨h, hh⟩
      · refine ⟨fun _ ↦ g, fun j₁ j₂ hne ↦ absurd (Fin.elim0 (Fin.cast rfl (by
            have h01 : j₁ = 0 := by omega
            have h02 : j₂ = 0 := by omega
            exact False.elim (hne (h01.trans h02.symm))))) id, fun _ ↦ Or.inl hg⟩
      · refine ⟨fun _ ↦ h, fun j₁ j₂ hne ↦ absurd (Fin.elim0 (Fin.cast rfl (by
            have h01 : j₁ = 0 := by omega
            have h02 : j₂ = 0 := by omega
            exact False.elim (hne (h01.trans h02.symm))))) id, fun _ ↦ Or.inr hh⟩
    · have hsq : (r - 1) ^ 2 + 1 ≤ m := by omega
      have hfirst := exists_strictMono_or_strictAnti_of_sq_le_of_injective hsq hf
      obtain ⟨e₀, he₀⟩ : ∃ e₀ : Fin r ↪o Fin m,
          StrictMono (f ∘ e₀) ∨ StrictAnti (f ∘ e₀) := by
        rcases hfirst with ⟨g, hg⟩ | ⟨h, hh⟩
        · exact ⟨g, Or.inl hg⟩
        · exact ⟨h, Or.inr hh⟩
      let S : Finset (Fin m) := (Finset.univ.image e₀)ᶜ
      have hS_card : S.card = m - r := by
        rw [Finset.card_compl, Finset.card_image_of_injective _ e₀.injective, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]
      let g : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
      have hfg_inj : Function.Injective (f ∘ g) := hf.comp g.injective
      have hm_rem : (t - 1) * r + (r - 1) ^ 2 + 1 ≤ S.card := by
        rw [hS_card]
        have hstep : t * r = (t - 1) * r + r := by
          calc t * r = ((t - 1) + 1) * r := by rw [Nat.sub_add_cancel ht_pos]
            _ = (t - 1) * r + r := by ring
        have hsub : (t + 1 - 1) * r = t * r := by simp
        rw [hsub, hstep] at hm
        omega
      obtain ⟨e_rem, hdisj_rem, hmono_rem⟩ := ih ht_pos hm_rem hfg_inj
      let e : Fin (t + 1) → (Fin r ↪o Fin m) :=
        Fin.cases e₀ (fun j ↦ (e_rem j).trans g)
      refine ⟨e, fun j₁ j₂ hne ↦ ?_, fun j ↦ ?_⟩
      · cases j₁ using Fin.cases with
        | zero =>
          cases j₂ using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j₂' =>
            rw [Set.disjoint_left]
            rintro x ⟨a, rfl⟩ ⟨b, hb⟩
            have hmem : g (e_rem j₂' b) ∈ S := S.orderEmbOfFin_mem rfl _
            simp only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
              not_exists] at hmem
            simp only [e, Fin.cases_zero, Fin.cases_succ, RelEmbedding.coe_trans,
              Function.comp_apply] at hb
            exact hmem a hb.symm
        | succ j₁' =>
          cases j₂ using Fin.cases with
          | zero =>
            rw [Set.disjoint_left]
            rintro x ⟨a, rfl⟩ ⟨b, hb⟩
            have hmem : g (e_rem j₁' a) ∈ S := S.orderEmbOfFin_mem rfl _
            simp only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
              not_exists] at hmem
            simp only [e, Fin.cases_zero, Fin.cases_succ, RelEmbedding.coe_trans,
              Function.comp_apply] at hb
            exact hmem b hb
          | succ j₂' =>
            have hne' : j₁' ≠ j₂' := fun h ↦ hne (congrArg Fin.succ h)
            rw [Set.disjoint_left]
            rintro x ⟨a, rfl⟩ ⟨b, hb⟩
            simp only [e, Fin.cases_succ, RelEmbedding.coe_trans, Function.comp_apply] at hb
            have hgab := g.injective hb.symm
            exact (hdisj_rem hne').le_bot ⟨⟨a, rfl⟩, ⟨b, hgab.symm⟩⟩
      · cases j using Fin.cases with
        | zero => simpa [e] using he₀
        | succ j' => simpa [e, Function.comp_assoc] using hmono_rem j'

/-- Explicit repeated Erdős–Szekeres lower bound on `minSquareNumber n`:
for every `n : ℕ`, `n ≤ 3 * (minSquareNumber n + 1) ^ 2` (so $s(n) = \Omega(\sqrt{n})$). -/
theorem erdos_szekeres_squareNumber (n : ℕ) :
    n ≤ 3 * (minSquareNumber n + 1) ^ 2 := by
  classical
  by_contra hlt
  push Not at hlt
  set r := minSquareNumber n + 1
  have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have ht : 1 ≤ 2 * r - 1 := by omega
  have hm : ((2 * r - 1) - 1) * r + (r - 1) ^ 2 + 1 ≤ n := by
    have hcalc : (2 * r - 2) * r + (r - 1) ^ 2 + 1 ≤ 3 * r ^ 2 := by
      zify [hr]
      have hr2 : (2 : ℤ) ≤ 2 * (r : ℤ) := by omega
      have h2r2 : ((2 * r - 2 : ℕ) : ℤ) = 2 * (r : ℤ) - 2 := by omega
      rw [h2r2]
      nlinarith
    have hsub : (2 * r - 1) - 1 = 2 * r - 2 := by omega
    rw [hsub]
    omega
  have hall : ∀ σ : Equiv.Perm (Fin n), IsRSquare σ r := fun σ ↦ by
    obtain ⟨e, hdisj, hmono⟩ := exists_disjoint_monotone_subseqs ht hm σ.injective
    let A := Finset.univ.filter (fun j : Fin (2 * r - 1) ↦ StrictMono (σ ∘ e j))
    let B := Finset.univ.filter (fun j : Fin (2 * r - 1) ↦ ¬ StrictMono (σ ∘ e j))
    have hsum : A.card + B.card = 2 * r - 1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hpick : ∃ S : Finset (Fin (2 * r - 1)), S.card = r ∧
        ((∀ j ∈ S, StrictMono (σ ∘ e j)) ∨ (∀ j ∈ S, StrictAnti (σ ∘ e j))) := by
      by_cases hA : r ≤ A.card
      · obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hA
        exact ⟨S, hScard, Or.inl fun j hj ↦ (Finset.mem_filter.mp (hSA hj)).2⟩
      · have hB : r ≤ B.card := by omega
        obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq hB
        refine ⟨S, hScard, Or.inr fun j hj ↦ ?_⟩
        have hnot := (Finset.mem_filter.mp (hSB hj)).2
        exact (hmono j).resolve_left hnot
    obtain ⟨S, hScard, hSmono⟩ := hpick
    let idx := S.orderEmbOfFin hScard
    refine ⟨fun j ↦ e (idx j), fun j₁ j₂ hne ↦ hdisj (idx.injective.ne hne), fun j₁ j₂ a b ↦ ?_⟩
    rcases hSmono with hsm | hsa
    · have h1 := (hsm (idx j₁) (S.orderEmbOfFin_mem hScard j₁)).lt_iff_lt (a := a) (b := b)
      have h2 := (hsm (idx j₂) (S.orderEmbOfFin_mem hScard j₂)).lt_iff_lt (a := a) (b := b)
      simpa using h1.trans h2.symm
    · have h1 := (hsa (idx j₁) (S.orderEmbOfFin_mem hScard j₁)).lt_iff_gt (a := a) (b := b)
      have h2 := (hsa (idx j₂) (S.orderEmbOfFin_mem hScard j₂)).lt_iff_gt (a := a) (b := b)
      simpa using h1.trans h2.symm
  have hle : r ≤ minSquareNumber n := le_minSquareNumber_iff.mpr hall
  omega

end ErdosSzekeresBaselines

end Papers.arxiv_2107_06974
