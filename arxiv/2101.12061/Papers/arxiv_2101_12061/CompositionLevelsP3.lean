module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Ting Keshia Yap, David Wehlau, Imed
   Zaguia, "Permutations Avoiding Certain Partially-ordered Patterns", arXiv:2101.12061 (v1),
   https://arxiv.org/abs/2101.12061, DOI: https://doi.org/10.37236/10206.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12061.CompositionLevelsDefs

/-!
# Enumeration of $Av_n(P_3)$ and the Bijection $f : \mathcal{C}_n \to Av_n(P_3)$

Formalization of Lemma 4.2 and Theorem 4.3 (Section 4.1, `\label{sect:av9-comps}`) of Yap,
Wehlau, and Zaguia, *Permutations Avoiding Certain Partially-ordered Patterns*
(`arXiv:2101.12061v1`), developed under standard Lean axioms:

- **Lemma 4.2 (`\label{lemma:av9-avn(P3)}`)**: counterexamples at `n = 2` for both the unshifted
  Fibonacci bound and universal sum decomposability (`erratum_lemma_4_2_card`,
  `erratum_lemma_4_2_sum`), sharp sum decomposability for `n ≥ 3`
  (`isSumDecomposable_of_avoids_popP3`), right-indecomposable decomposition
  (`avoidsPOP_popP3_partition`), and repaired count `card_avoids_popP3` (`|Av_n(P_3)| = F(n + 1)`).
- **Theorem 4.3 (`\label{thm:av9-comps,P3}`)**: explicit bijection `compToPopP3Perm` /
  `compP3Equiv` from $\mathcal{C}_n$ to $Av_n(P_3)$ via block inflation of `12⋯k`, explicit
  inverse `popP3ToComp` with recursive inverse laws, and Table `table:av9-f-correspondence`
  verification for `n = 1..4`.
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm

/-! ### Lemma 4.2: Enumeration and sum decomposition of $Av_n(P_3)$ -/

private lemma avoidsPOP_popP3_perm1 : perm1.AvoidsPOP popP3 :=
  (mem_avoidsPOPOfSize.mp (by rw [table6_avoidsPOP_popP3_checks.2.2.2.2.1]; simp)).2

private lemma avoidsPOP_popP3_perm21 : perm21.AvoidsPOP popP3 :=
  (mem_avoidsPOPOfSize.mp (by rw [table6_avoidsPOP_popP3_checks.2.2.2.2.2.1]; simp)).2

/-- Erratum to Lemma 4.2 (`\label{lemma:av9-avn(P3)}`): with `F(0) = 0, F(1) = 1` (`Nat.fib`),
`|Av_2(P_3)| = 2 ≠ 1 = F(2)`. -/
theorem erratum_lemma_4_2_card :
    (avoidsPOPOfSize 2 popP3).card = 2 ∧ Nat.fib 2 = 1 ∧
      (avoidsPOPOfSize 2 popP3).card ≠ Nat.fib 2 := by
  rw [table6_avoidsPOP_popP3_checks.2.1]
  decide

/-- Erratum to Lemma 4.2 (`\label{lemma:av9-avn(P3)}`): `21 ∈ Av_2(P_3)` is sum indecomposable,
so sum decomposability requires `n ≥ 3` rather than `n ≥ 2`. -/
theorem erratum_lemma_4_2_sum :
    perm21 ∈ avoidsPOPOfSize 2 popP3 ∧ perm21.IsSumIrreducible :=
  ⟨by rw [table6_avoidsPOP_popP3_checks.2.2.2.2.2.1]; simp, isSumIrreducible_perm21⟩

/-- Every permutation of size `n ≥ 3` avoiding $P_3$ is sum decomposable (sharp Lemma 4.2). -/
theorem isSumDecomposable_of_avoids_popP3 {π : PatternPerm} (h3 : 3 ≤ π.size)
    (hav : π.AvoidsPOP popP3) : π.IsSumReducible := by
  rw [isSumReducible_iff]
  have hav2 := (avoidsPOP_popP3_iff_add_two π).mp hav
  let p₂ : Fin π.size := ⟨π.size - 2, by omega⟩
  let p₁ : Fin π.size := ⟨π.size - 1, by omega⟩
  by_cases h12 : π.perm p₂ < π.perm p₁
  · refine ⟨π.size - 1, by omega, by omega, fun i j hi hj ↦ ?_⟩
    have hj_eq : j = p₁ := Fin.ext (by have := j.isLt; simp only [p₁]; omega)
    subst hj_eq
    rcases lt_or_eq_of_le (show i.val ≤ π.size - 2 by omega) with hlt | heq
    · exact hav2 i p₁ (by simp only [p₁]; omega)
    · exact (Fin.ext (by simp only [p₂]; omega) : i = p₂) ▸ h12
  · have h21 : π.perm p₁ < π.perm p₂ :=
      lt_of_le_of_ne (not_lt.mp h12) fun h ↦ by
        have := congrArg Fin.val (π.perm.injective h)
        simp only [p₁, p₂] at this; omega
    refine ⟨π.size - 2, by omega, by omega, fun i j hi hj ↦ ?_⟩
    have hi_p1 : π.perm i < π.perm p₁ := hav2 i p₁ (by simp only [p₁]; omega)
    rcases eq_or_lt_of_le hj with hj_eq | hj_gt
    · exact hi_p1.trans ((Fin.ext (by simp only [p₂]; omega) : p₂ = j) ▸ h21)
    · exact (Fin.ext (by have := j.isLt; simp only [p₁]; omega) : p₁ = j) ▸ hi_p1

/-- A sum-indecomposable permutation avoiding $P_3$ must be `1` or `21`. -/
theorem eq_perm1_or_perm21_of_isSumIndecomposable_of_avoids_popP3 {β : PatternPerm}
    (hind : β.IsSumIrreducible) (hav : β.AvoidsPOP popP3) : β = perm1 ∨ β = perm21 := by
  have hle : β.size ≤ 2 := by
    by_contra hlt
    exact (isSumIrreducible_iff β).mp hind (isSumDecomposable_of_avoids_popP3 (by omega) hav)
  have hpos := β.size_pos
  rcases Nat.lt_or_eq_of_le hle with hlt | h2
  · exact Or.inl (eq_perm1_of_size_eq_one (by omega))
  · rcases eq_of_size_eq_two h2 with rfl | rfl
    · exact absurd isSumReducible_perm12 ((isSumIrreducible_iff perm12).mp hind)
    · exact Or.inr rfl

/-- Direct-sum right-factor avoidance for `perm1` with respect to $P_3$. -/
theorem avoidsPOP_popP3_directSum_perm1_iff (σ : PatternPerm) :
    (σ.directSum perm1).AvoidsPOP popP3 ↔ σ.AvoidsPOP popP3 := by
  rw [avoidsPOP_popP3_directSum_iff]
  exact ⟨And.left, fun h ↦ ⟨h, avoidsPOP_popP3_perm1⟩⟩

/-- Direct-sum right-factor avoidance for `perm21` with respect to $P_3$. -/
theorem avoidsPOP_popP3_directSum_perm21_iff (σ : PatternPerm) :
    (σ.directSum perm21).AvoidsPOP popP3 ↔ σ.AvoidsPOP popP3 := by
  rw [avoidsPOP_popP3_directSum_iff]
  exact ⟨And.left, fun h ↦ ⟨h, avoidsPOP_popP3_perm21⟩⟩

/-- Embedding appending `perm1` on the right via direct sum (`σ ↦ σ ⊕ 1`). -/
def appendPerm1Emb : PatternPerm ↪ PatternPerm where
  toFun σ := σ.directSum perm1
  inj' _ _ h := (directSum_inj_of_isSumIrreducible_right
    isSumIrreducible_perm1 isSumIrreducible_perm1 h).1

theorem appendPerm1Emb_def :
    appendPerm1Emb = ⟨fun σ ↦ σ.directSum perm1, fun _ _ h ↦
      (directSum_inj_of_isSumIrreducible_right
        isSumIrreducible_perm1 isSumIrreducible_perm1 h).1⟩ := by rfl

@[simp, grind =] theorem appendPerm1Emb_apply (σ : PatternPerm) :
    appendPerm1Emb σ = σ.directSum perm1 := by rfl

/-- Embedding appending `perm21` on the right via direct sum (`σ ↦ σ ⊕ 21`). -/
def appendPerm21Emb : PatternPerm ↪ PatternPerm where
  toFun σ := σ.directSum perm21
  inj' _ _ h := (directSum_inj_of_isSumIrreducible_right
    isSumIrreducible_perm21 isSumIrreducible_perm21 h).1

theorem appendPerm21Emb_def :
    appendPerm21Emb = ⟨fun σ ↦ σ.directSum perm21, fun _ _ h ↦
      (directSum_inj_of_isSumIrreducible_right
        isSumIrreducible_perm21 isSumIrreducible_perm21 h).1⟩ := by rfl

@[simp, grind =] theorem appendPerm21Emb_apply (σ : PatternPerm) :
    appendPerm21Emb σ = σ.directSum perm21 := by rfl

/-- Disjointness and exhaustion of $Av_{n+3}(P_3)$ via right-indecomposable factors `1` and
`21`. -/
theorem avoidsPOP_popP3_partition (n : ℕ) :
    avoidsPOPOfSize (n + 3) popP3 =
      (avoidsPOPOfSize (n + 2) popP3).map appendPerm1Emb ∪
        (avoidsPOPOfSize (n + 1) popP3).map appendPerm21Emb ∧
    Disjoint ((avoidsPOPOfSize (n + 2) popP3).map appendPerm1Emb)
      ((avoidsPOPOfSize (n + 1) popP3).map appendPerm21Emb) := by
  refine ⟨?_, ?_⟩
  · ext π
    simp only [Finset.mem_union, Finset.mem_map, mem_avoidsPOPOfSize, appendPerm1Emb_apply,
      appendPerm21Emb_apply]
    constructor
    · rintro ⟨hsz, hav⟩
      have hdec := isSumDecomposable_of_avoids_popP3 (by omega) hav
      obtain ⟨⟨α, β⟩, ⟨hβ, rfl⟩, _⟩ := existsUnique_directSum_right_irreducible hdec
      obtain ⟨hα_av, hβ_av⟩ := (avoidsPOP_popP3_directSum_iff α β).mp hav
      rcases eq_perm1_or_perm21_of_isSumIndecomposable_of_avoids_popP3 hβ hβ_av with rfl | rfl
      · exact Or.inl ⟨α, ⟨by simp [size_directSum, size_perm1] at hsz; omega, hα_av⟩, rfl⟩
      · exact Or.inr ⟨α, ⟨by simp [size_directSum, size_perm21] at hsz; omega, hα_av⟩, rfl⟩
    · rintro (⟨σ, ⟨hsz, hav⟩, rfl⟩ | ⟨σ, ⟨hsz, hav⟩, rfl⟩)
      · exact ⟨by simp [size_directSum, size_perm1, hsz],
          (avoidsPOP_popP3_directSum_perm1_iff σ).mpr hav⟩
      · exact ⟨by simp [size_directSum, size_perm21, hsz],
          (avoidsPOP_popP3_directSum_perm21_iff σ).mpr hav⟩
  · rw [Finset.disjoint_left]
    intro π h1 h2
    rcases Finset.mem_map.mp h1 with ⟨σ₁, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨σ₂, _, heq⟩
    simp only [appendPerm1Emb_apply, appendPerm21Emb_apply] at heq
    have hneq := (directSum_inj_of_isSumIrreducible_right
      isSumIrreducible_perm21 isSumIrreducible_perm1 heq).2
    have hsz := congrArg PatternPerm.size hneq
    simp at hsz

/-- Sharp repair of Lemma 4.2 (`\label{lemma:av9-avn(P3)}`): `|Av_n(P_3)| = F(n + 1)` for all
`n ≥ 1`. -/
theorem card_avoids_popP3 (n : ℕ) (hn : 1 ≤ n) :
    (avoidsPOPOfSize n popP3).card = Nat.fib (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · omega
    · rw [table6_avoidsPOP_popP3_checks.1]; decide
    · rw [table6_avoidsPOP_popP3_checks.2.1]; decide
    · obtain ⟨hunion, hdisj⟩ := avoidsPOP_popP3_partition k
      have hf : Nat.fib ((k + 2) + 2) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega),
        show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
        show k + 3 + 1 = (k + 2) + 2 by omega, hf]
      ring

/-! ### Theorem 4.3: Explicit bijection $f : \mathcal{C}_n \to Av_n(P_3)$ -/

/-- Map $f$ of Theorem 4.3 sending a composition `c` of `n ≥ 1` of `1`s and `2`s to
`12⋯k[α_1, …, α_k]` where `α_i = 1` if `c_i = 1` and `α_i = 21` if `c_i = 2`. -/
def compToPopP3Perm {n : ℕ} (hn : 1 ≤ n) (c : Composition n) : PatternPerm :=
  let hk : 0 < c.blocks.length := by rw [Composition.blocks_length]; exact c.length_pos_of_pos hn
  (increasingPerm c.blocks.length hk).inflate
    fun i ↦ if c.blocks[i.val] = 1 then perm1 else perm21

theorem compToPopP3Perm_def {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    compToPopP3Perm hn c =
      (increasingPerm c.blocks.length
        (by rw [Composition.blocks_length]; exact c.length_pos_of_pos hn)).inflate
          fun i ↦ if c.blocks[i.val] = 1 then perm1 else perm21 := by rfl

private lemma inflate_congr_base {σ₁ σ₂ : PatternPerm} (h : σ₁ = σ₂)
    (α : Fin σ₁.size → PatternPerm) :
    σ₁.inflate α = σ₂.inflate (fun i ↦ α (i.cast (congrArg PatternPerm.size h.symm))) := by
  subst h; rfl

private lemma increasingPerm_succ (k : ℕ) (hk : 0 < k) :
    increasingPerm (k + 1) (Nat.succ_pos k) = (increasingPerm k hk).directSum perm1 := by
  refine eq_of_size_eq (by simp [size_increasingPerm, size_directSum, size_perm1]) fun x ↦ ?_
  have h1 : (increasingPerm (k + 1) (Nat.succ_pos k)).perm x = x := by
    rw [perm_increasingPerm]; rfl
  rw [h1, val_perm_directSum]
  have hszk : (increasingPerm k hk).size = k := size_increasingPerm k hk
  split_ifs with hx
  · simp only [perm_increasingPerm, Equiv.Perm.one_apply]
    rfl
  · have hx' : ¬ x.val < (increasingPerm k hk).size := hx
    have hlt : x.val < k + 1 := by
      have hxlt := x.isLt; have hsz1 := size_increasingPerm (k + 1) (Nat.succ_pos k); omega
    have hkx : x.val = k := by omega
    have hp : ∀ q : Fin perm1.size, (perm1.perm q).val = 0 := fun q ↦ Fin.val_eq_zero _
    rw [hp, hszk, add_zero, hkx]

private lemma increasingPerm_inflate_succ (k : ℕ) (hk : 0 < k)
    (α : Fin (increasingPerm (k + 1) (Nat.succ_pos k)).size → PatternPerm) :
    (increasingPerm (k + 1) (Nat.succ_pos k)).inflate α =
      ((increasingPerm k hk).inflate (fun i ↦
        α ⟨i.val, by
          have hi := i.isLt
          have h1 := size_increasingPerm k hk
          have h2 := size_increasingPerm (k + 1) (Nat.succ_pos k)
          omega⟩)).directSum
        (α ⟨k, by rw [size_increasingPerm]; omega⟩) := by
  let β : Fin perm12.size → PatternPerm :=
    fun i ↦ if i.val = 0 then increasingPerm k hk else perm1
  have h0 : β 0 = increasingPerm k hk := by dsimp [β]
  have h1 : β 1 = perm1 := by dsimp [β]
  have hinc : perm12.inflate β = increasingPerm (k + 1) (Nat.succ_pos k) := by
    rw [perm12_inflate, h0, h1]
    exact (increasingPerm_succ k hk).symm
  rw [inflate_congr_base hinc.symm α, inflate_assoc, perm12_inflate,
    inflate_congr_base h0, inflate_congr_base h1, perm1_inflate]
  congr 1
  · congr 1
    funext j
    congr 1
    apply Fin.ext
    rw [Fin.val_cast, val_inflateBlockEmb, inflatePosOffset_zero, zero_add, Fin.val_cast]
  · congr 1
    apply Fin.ext
    rw [Fin.val_cast, val_inflateBlockEmb, Fin.val_cast, Fin.val_zero, add_zero]
    have hs := inflatePosOffset_succ perm12 β 0 (by simp [size_perm12])
    rw [inflatePosOffset_zero, zero_add] at hs
    have h0' : (β 0).size = k := by rw [h0, size_increasingPerm]
    rw [h0'] at hs
    exact hs

private lemma appendTwo_ones_zero :
    appendTwo (Composition.ones 0) = Composition.single 2 (by decide) := by
  apply Composition.ext
  simp [appendTwo_blocks]

/-- Evaluation of `compToPopP3Perm` on the singleton composition `1`. -/
@[simp, grind =] theorem compToPopP3Perm_single_one :
    compToPopP3Perm Nat.one_pos (Composition.single 1 Nat.one_pos) = perm1 := by
  rw [compToPopP3Perm_def]
  have hlen : (Composition.single 1 Nat.one_pos).blocks.length = 1 := by simp
  have hbase : increasingPerm (Composition.single 1 Nat.one_pos).blocks.length
      (by rw [Composition.blocks_length]
          exact (Composition.single 1 Nat.one_pos).length_pos_of_pos Nat.one_pos) = perm1 := by
    simp only [hlen, increasingPerm_one]
  rw [inflate_congr_base hbase, perm1_inflate]
  simp

/-- Evaluation of `compToPopP3Perm` on the singleton composition `2`. -/
@[simp, grind =] theorem compToPopP3Perm_single_two :
    compToPopP3Perm (by decide) (Composition.single 2 (by decide)) = perm21 := by
  rw [compToPopP3Perm_def]
  have hlen : (Composition.single 2 (by decide)).blocks.length = 1 := by simp
  have hbase : increasingPerm (Composition.single 2 (by decide)).blocks.length
      (by rw [Composition.blocks_length]
          exact (Composition.single 2 (by decide)).length_pos_of_pos (by decide)) = perm1 := by
    simp only [hlen, increasingPerm_one]
  rw [inflate_congr_base hbase, perm1_inflate]
  simp

/-- Recursive step of `compToPopP3Perm` for appending `1`: `f(c + 1) = f(c) ⊕ 1`. -/
@[simp, grind =] theorem compToPopP3Perm_appendOne {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    compToPopP3Perm (by omega : 1 ≤ n + 1) (appendOne c) =
      (compToPopP3Perm hn c).directSum perm1 := by
  rw [compToPopP3Perm_def, compToPopP3Perm_def]
  have hk : 0 < c.blocks.length := by rw [Composition.blocks_length]; exact c.length_pos_of_pos hn
  have hlen : (appendOne c).blocks.length = c.blocks.length + 1 := appendOne_length c
  have hbase : increasingPerm (appendOne c).blocks.length
      (by rw [Composition.blocks_length]; exact (appendOne c).length_pos_of_pos (by omega)) =
      increasingPerm (c.blocks.length + 1) (Nat.succ_pos c.blocks.length) := by
    congr 1
  rw [inflate_congr_base hbase, increasingPerm_inflate_succ c.blocks.length hk]
  congr 1
  · congr 1
    funext i
    have hi : i.val < c.blocks.length := by
      have hlt := i.isLt; have hsz := size_increasingPerm c.blocks.length hk; omega
    simp only [Fin.val_cast, appendOne_blocks, List.getElem_append_left hi]
  · simp only [Fin.val_cast, appendOne_blocks, List.getElem_append_right (le_refl _),
      Nat.sub_self, List.getElem_cons_zero]
    rfl

/-- Recursive step of `compToPopP3Perm` for appending `2`: `f(c + 2) = f(c) ⊕ 21`. -/
@[simp, grind =] theorem compToPopP3Perm_appendTwo {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    compToPopP3Perm (by omega : 1 ≤ n + 2) (appendTwo c) =
      (compToPopP3Perm hn c).directSum perm21 := by
  rw [compToPopP3Perm_def, compToPopP3Perm_def]
  have hk : 0 < c.blocks.length := by rw [Composition.blocks_length]; exact c.length_pos_of_pos hn
  have hlen : (appendTwo c).blocks.length = c.blocks.length + 1 := appendTwo_length c
  have hbase : increasingPerm (appendTwo c).blocks.length
      (by rw [Composition.blocks_length]; exact (appendTwo c).length_pos_of_pos (by omega)) =
      increasingPerm (c.blocks.length + 1) (Nat.succ_pos c.blocks.length) := by
    congr 1
  rw [inflate_congr_base hbase, increasingPerm_inflate_succ c.blocks.length hk]
  congr 1
  · congr 1
    funext i
    have hi : i.val < c.blocks.length := by
      have hlt := i.isLt; have hsz := size_increasingPerm c.blocks.length hk; omega
    simp only [Fin.val_cast, appendTwo_blocks, List.getElem_append_left hi]
  · simp only [Fin.val_cast, appendTwo_blocks, List.getElem_append_right (le_refl _),
      Nat.sub_self, List.getElem_cons_zero]
    simp

/-- Every `compToPopP3Perm hn c` for `c ∈ compSetC n` has size `n`. -/
theorem size_compToPopP3Perm {n : ℕ} (hn : 1 ≤ n) {c : Composition n} (hc : c ∈ compSetC n) :
    (compToPopP3Perm hn c).size = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · omega
    · rw [compSetC_one, Finset.mem_singleton] at hc
      subst hc
      rw [compToPopP3Perm_single_one, size_perm1]
    · rw [compSetC_add_two, compSetC_one, compSetC_zero, Finset.mem_union,
        Finset.mem_map, Finset.mem_map] at hc
      rcases hc with ⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩
      · rw [Finset.mem_singleton] at hc₁
        subst hc₁
        rw [appendOneEmb_apply, compToPopP3Perm_appendOne Nat.one_pos]
        simp [size_directSum, size_perm1]
      · rw [Finset.mem_singleton] at hc₂
        subst hc₂
        rw [appendTwoEmb_apply, appendTwo_ones_zero, compToPopP3Perm_single_two, size_perm21]
    · rw [compSetC_add_two, Finset.mem_union, Finset.mem_map, Finset.mem_map] at hc
      rcases hc with ⟨c₁, hc₁, rfl⟩ | ⟨c₂, hc₂, rfl⟩
      · rw [appendOneEmb_apply, compToPopP3Perm_appendOne (by omega), size_directSum,
          ih (k + 2) (by omega) (by omega) hc₁, size_perm1]
      · rw [appendTwoEmb_apply, compToPopP3Perm_appendTwo (by omega), size_directSum,
          ih (k + 1) (by omega) (by omega) hc₂, size_perm21]

/-- Every `compToPopP3Perm hn c` avoids $P_3$. -/
theorem avoidsPOP_compToPopP3Perm {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    (compToPopP3Perm hn c).AvoidsPOP popP3 := by
  rw [compToPopP3Perm_def]
  have hk : 0 < c.blocks.length := by rw [Composition.blocks_length]; exact c.length_pos_of_pos hn
  have hsz : (increasingPerm c.blocks.length hk).size = c.blocks.length :=
    size_increasingPerm c.blocks.length hk
  have hav : ((increasingPerm c.blocks.length hk).inflate
      (fun i : Fin c.blocks.length ↦
        if c.blocks[i.val] = 1 then perm1 else perm21)).AvoidsPOP popP3 := by
    rw [avoidsPOP_popP3_inflate_increasingPerm]
    intro r
    split_ifs
    · exact avoidsPOP_popP3_perm1
    · exact avoidsPOP_popP3_perm21
  exact hav

/-- Injectivity of `compToPopP3Perm` on `compSetC n`. -/
theorem compToPopP3Perm_injective {n : ℕ} (hn : 1 ≤ n) {c₁ c₂ : Composition n}
    (hc₁ : c₁ ∈ compSetC n) (hc₂ : c₂ ∈ compSetC n)
    (heq : compToPopP3Perm hn c₁ = compToPopP3Perm hn c₂) : c₁ = c₂ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · omega
    · rw [compSetC_one, Finset.mem_singleton] at hc₁ hc₂
      rw [hc₁, hc₂]
    · rw [compSetC_add_two, compSetC_one, compSetC_zero, Finset.mem_union,
        Finset.mem_map, Finset.mem_map] at hc₁ hc₂
      rcases hc₁ with ⟨a₁, ha₁, rfl⟩ | ⟨b₁, hb₁, rfl⟩ <;>
        rcases hc₂ with ⟨a₂, ha₂, rfl⟩ | ⟨b₂, hb₂, rfl⟩
      · rw [Finset.mem_singleton] at ha₁ ha₂; subst ha₁ ha₂; rfl
      · rw [Finset.mem_singleton] at ha₁ hb₂; subst ha₁ hb₂
        simp only [appendOneEmb_apply, appendTwoEmb_apply, appendTwo_ones_zero] at heq
        rw [compToPopP3Perm_appendOne Nat.one_pos, compToPopP3Perm_single_one,
          compToPopP3Perm_single_two] at heq
        have hbad : (perm1.directSum perm1).IsSumReducible :=
          (isSumReducible_iff_exists_directSum _).mpr ⟨perm1, perm1, rfl⟩
        rw [heq] at hbad
        exact absurd hbad ((isSumIrreducible_iff _).mp isSumIrreducible_perm21)
      · rw [Finset.mem_singleton] at hb₁ ha₂; subst hb₁ ha₂
        simp only [appendOneEmb_apply, appendTwoEmb_apply, appendTwo_ones_zero] at heq
        rw [compToPopP3Perm_appendOne Nat.one_pos, compToPopP3Perm_single_one,
          compToPopP3Perm_single_two] at heq
        have hbad : (perm1.directSum perm1).IsSumReducible :=
          (isSumReducible_iff_exists_directSum _).mpr ⟨perm1, perm1, rfl⟩
        rw [← heq] at hbad
        exact absurd hbad ((isSumIrreducible_iff _).mp isSumIrreducible_perm21)
      · rw [Finset.mem_singleton] at hb₁ hb₂; subst hb₁ hb₂; rfl
    · rw [compSetC_add_two, Finset.mem_union, Finset.mem_map, Finset.mem_map] at hc₁ hc₂
      rcases hc₁ with ⟨a₁, ha₁, rfl⟩ | ⟨b₁, hb₁, rfl⟩ <;>
        rcases hc₂ with ⟨a₂, ha₂, rfl⟩ | ⟨b₂, hb₂, rfl⟩
      · simp only [appendOneEmb_apply] at heq
        rw [compToPopP3Perm_appendOne (by omega : 1 ≤ k + 2),
          compToPopP3Perm_appendOne (by omega : 1 ≤ k + 2)] at heq
        have ha := (directSum_inj_of_isSumIrreducible_right
          isSumIrreducible_perm1 isSumIrreducible_perm1 heq).1
        rw [ih (k + 2) (by omega) (by omega) ha₁ ha₂ ha]
      · simp only [appendOneEmb_apply, appendTwoEmb_apply] at heq
        rw [compToPopP3Perm_appendOne (by omega : 1 ≤ k + 2),
          compToPopP3Perm_appendTwo (by omega : 1 ≤ k + 1)] at heq
        have hneq := (directSum_inj_of_isSumIrreducible_right
          isSumIrreducible_perm1 isSumIrreducible_perm21 heq).2
        have hsz := congrArg PatternPerm.size hneq
        simp at hsz
      · simp only [appendOneEmb_apply, appendTwoEmb_apply] at heq
        rw [compToPopP3Perm_appendTwo (by omega : 1 ≤ k + 1),
          compToPopP3Perm_appendOne (by omega : 1 ≤ k + 2)] at heq
        have hneq := (directSum_inj_of_isSumIrreducible_right
          isSumIrreducible_perm21 isSumIrreducible_perm1 heq).2
        have hsz := congrArg PatternPerm.size hneq
        simp at hsz
      · simp only [appendTwoEmb_apply] at heq
        rw [compToPopP3Perm_appendTwo (by omega : 1 ≤ k + 1),
          compToPopP3Perm_appendTwo (by omega : 1 ≤ k + 1)] at heq
        have hb := (directSum_inj_of_isSumIrreducible_right
          isSumIrreducible_perm21 isSumIrreducible_perm21 heq).1
        rw [ih (k + 1) (by omega) (by omega) hb₁ hb₂ hb]

/-- Subtype restriction `compToPopP3 : compSetC n → avoidsPOPOfSize n popP3`. -/
def compToPopP3 {n : ℕ} (hn : 1 ≤ n) (c : compSetC n) : avoidsPOPOfSize n popP3 :=
  ⟨compToPopP3Perm hn c.1, mem_avoidsPOPOfSize.mpr
    ⟨size_compToPopP3Perm hn c.2, avoidsPOP_compToPopP3Perm hn c.1⟩⟩

theorem compToPopP3_def {n : ℕ} (hn : 1 ≤ n) (c : compSetC n) :
    compToPopP3 hn c = ⟨compToPopP3Perm hn c.1, mem_avoidsPOPOfSize.mpr
      ⟨size_compToPopP3Perm hn c.2, avoidsPOP_compToPopP3Perm hn c.1⟩⟩ := by rfl

@[simp, grind =] theorem compToPopP3_coe {n : ℕ} (hn : 1 ≤ n) (c : compSetC n) :
    (compToPopP3 hn c).1 = compToPopP3Perm hn c.1 := by rfl

theorem compToPopP3_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (compToPopP3 hn) :=
  fun c₁ c₂ h ↦ Subtype.ext (compToPopP3Perm_injective hn c₁.2 c₂.2 (congrArg Subtype.val h))

/-- Explicit bijection `f : 𝒞_n ≃ Av_n(P_3)` for `n ≥ 1` (Theorem 4.3). -/
noncomputable def compP3Equiv (n : ℕ) (hn : 1 ≤ n) : compSetC n ≃ avoidsPOPOfSize n popP3 :=
  Equiv.ofBijective (compToPopP3 hn)
    ((Fintype.bijective_iff_injective_and_card (compToPopP3 hn)).mpr
      ⟨compToPopP3_injective hn, by
        simp only [Fintype.card_coe, card_compSetC n hn, card_avoids_popP3 n hn]⟩)

@[simp, grind =] theorem compP3Equiv_apply (n : ℕ) (hn : 1 ≤ n) (c : compSetC n) :
    (compP3Equiv n hn c).1 = compToPopP3Perm hn c.1 := by rfl

/-- Explicit inverse $f^{-1} : Av_n(P_3) \to \mathcal{C}_n$ for `n ≥ 1`. -/
noncomputable def popP3ToComp {n : ℕ} (hn : 1 ≤ n) : avoidsPOPOfSize n popP3 → compSetC n :=
  (compP3Equiv n hn).symm

theorem popP3ToComp_def {n : ℕ} (hn : 1 ≤ n) :
    @popP3ToComp n hn = (compP3Equiv n hn).symm := by rfl

@[simp, grind =] theorem compP3Equiv_symm_eq {n : ℕ} (hn : 1 ≤ n) :
    (compP3Equiv n hn).symm = popP3ToComp hn := by rfl

@[simp, grind =] theorem compToPopP3_popP3ToComp {n : ℕ} (hn : 1 ≤ n)
    (π : avoidsPOPOfSize n popP3) :
    compToPopP3 hn (popP3ToComp hn π) = π :=
  (compP3Equiv n hn).apply_symm_apply π

@[simp, grind =] theorem popP3ToComp_compToPopP3 {n : ℕ} (hn : 1 ≤ n) (c : compSetC n) :
    popP3ToComp hn (compToPopP3 hn c) = c :=
  (compP3Equiv n hn).symm_apply_apply c

/-- Base equation `f⁻¹(1) = 1`. -/
theorem popP3ToComp_perm1 :
    (popP3ToComp Nat.one_pos ⟨perm1, by
      rw [table6_avoidsPOP_popP3_checks.2.2.2.2.1]; simp⟩).1 =
      Composition.single 1 Nat.one_pos := by
  let c : compSetC 1 := ⟨Composition.single 1 Nat.one_pos, by rw [compSetC_one]; simp⟩
  have hc : compToPopP3 Nat.one_pos c = ⟨perm1, by
      rw [table6_avoidsPOP_popP3_checks.2.2.2.2.1]; simp⟩ :=
    Subtype.ext compToPopP3Perm_single_one
  rw [← hc]
  exact congrArg Subtype.val (popP3ToComp_compToPopP3 Nat.one_pos c)

/-- Base equation `f⁻¹(21) = 2`. -/
theorem popP3ToComp_perm21 :
    (popP3ToComp (by decide : 1 ≤ 2) ⟨perm21, by
      rw [table6_avoidsPOP_popP3_checks.2.2.2.2.2.1]; simp⟩).1 =
      Composition.single 2 (by decide) := by
  let c : compSetC 2 :=
    ⟨Composition.single 2 (by decide), mem_compSetC.mpr ((isOneTwoComp_iff _).mpr (by simp))⟩
  have hc : compToPopP3 (by decide) c = ⟨perm21, by
      rw [table6_avoidsPOP_popP3_checks.2.2.2.2.2.1]; simp⟩ :=
    Subtype.ext compToPopP3Perm_single_two
  rw [← hc]
  exact congrArg Subtype.val (popP3ToComp_compToPopP3 (by decide) c)

/-- Recursive equation `f⁻¹(σ ⊕ 1) = f⁻¹(σ) + 1`. -/
theorem popP3ToComp_directSum_perm1 {n : ℕ} (hn : 1 ≤ n) (σ : avoidsPOPOfSize n popP3) :
    (popP3ToComp (by omega : 1 ≤ n + 1) ⟨σ.1.directSum perm1, by
      have hmem := mem_avoidsPOPOfSize.mp σ.2
      exact mem_avoidsPOPOfSize.mpr ⟨by simp [size_directSum, size_perm1, hmem.1],
        (avoidsPOP_popP3_directSum_perm1_iff σ.1).mpr hmem.2⟩⟩).1 =
      appendOne (popP3ToComp hn σ).1 := by
  have hmemσ := mem_avoidsPOPOfSize.mp σ.2
  have hmem1 : σ.1.directSum perm1 ∈ avoidsPOPOfSize (n + 1) popP3 :=
    mem_avoidsPOPOfSize.mpr ⟨by simp [size_directSum, size_perm1, hmemσ.1],
      (avoidsPOP_popP3_directSum_perm1_iff σ.1).mpr hmemσ.2⟩
  apply compToPopP3Perm_injective (by omega : 1 ≤ n + 1) (Subtype.prop _)
    (mem_compSetC.mpr ((isOneTwoComp_appendOne _).mpr (mem_compSetC.mp (popP3ToComp hn σ).2)))
  have hL : compToPopP3Perm (by omega : 1 ≤ n + 1)
      (popP3ToComp (by omega : 1 ≤ n + 1) ⟨σ.1.directSum perm1, hmem1⟩).1 =
      σ.1.directSum perm1 :=
    congrArg Subtype.val (compToPopP3_popP3ToComp (by omega : 1 ≤ n + 1) _)
  rw [hL, compToPopP3Perm_appendOne hn, ← compToPopP3_coe hn (popP3ToComp hn σ),
    compToPopP3_popP3ToComp]

/-- Recursive equation `f⁻¹(σ ⊕ 21) = f⁻¹(σ) + 2`. -/
theorem popP3ToComp_directSum_perm21 {n : ℕ} (hn : 1 ≤ n) (σ : avoidsPOPOfSize n popP3) :
    (popP3ToComp (by omega : 1 ≤ n + 2) ⟨σ.1.directSum perm21, by
      have hmem := mem_avoidsPOPOfSize.mp σ.2
      exact mem_avoidsPOPOfSize.mpr ⟨by simp [size_directSum, size_perm21, hmem.1],
        (avoidsPOP_popP3_directSum_perm21_iff σ.1).mpr hmem.2⟩⟩).1 =
      appendTwo (popP3ToComp hn σ).1 := by
  have hmemσ := mem_avoidsPOPOfSize.mp σ.2
  have hmem2 : σ.1.directSum perm21 ∈ avoidsPOPOfSize (n + 2) popP3 :=
    mem_avoidsPOPOfSize.mpr ⟨by simp [size_directSum, size_perm21, hmemσ.1],
      (avoidsPOP_popP3_directSum_perm21_iff σ.1).mpr hmemσ.2⟩
  apply compToPopP3Perm_injective (by omega : 1 ≤ n + 2) (Subtype.prop _)
    (mem_compSetC.mpr ((isOneTwoComp_appendTwo _).mpr (mem_compSetC.mp (popP3ToComp hn σ).2)))
  have hL : compToPopP3Perm (by omega : 1 ≤ n + 2)
      (popP3ToComp (by omega : 1 ≤ n + 2) ⟨σ.1.directSum perm21, hmem2⟩).1 =
      σ.1.directSum perm21 :=
    congrArg Subtype.val (compToPopP3_popP3ToComp (by omega : 1 ≤ n + 2) _)
  rw [hL, compToPopP3Perm_appendTwo hn, ← compToPopP3_coe hn (popP3ToComp hn σ),
    compToPopP3_popP3ToComp]

/-- General right-factor inverse formula `f⁻¹(12[α, β]) = f⁻¹(α) + |β|` when `β` is sum
indecomposable (`L1928`). -/
theorem popP3ToComp_directSum_of_isSumIndecomposable {α β : PatternPerm}
    (hβ : β.IsSumIrreducible) (hav : (α.directSum β).AvoidsPOP popP3) :
    (popP3ToComp (Nat.le_trans α.size_pos (by simp [size_directSum]))
      ⟨α.directSum β, mem_avoidsPOPOfSize.mpr ⟨rfl, hav⟩⟩).1 =
      (popP3ToComp α.size_pos ⟨α, mem_avoidsPOPOfSize.mpr
        ⟨rfl, ((avoidsPOP_popP3_directSum_iff α β).mp hav).1⟩⟩).1.append
        (Composition.single β.size β.size_pos) := by
  have hβ_av := ((avoidsPOP_popP3_directSum_iff α β).mp hav).2
  rcases eq_perm1_or_perm21_of_isSumIndecomposable_of_avoids_popP3 hβ hβ_av with rfl | rfl
  · have h := popP3ToComp_directSum_perm1 α.size_pos ⟨α, mem_avoidsPOPOfSize.mpr
      ⟨rfl, ((avoidsPOP_popP3_directSum_iff α perm1).mp hav).1⟩⟩
    simpa [appendOne_def, size_directSum, size_perm1] using h
  · have h := popP3ToComp_directSum_perm21 α.size_pos ⟨α, mem_avoidsPOPOfSize.mpr
      ⟨rfl, ((avoidsPOP_popP3_directSum_iff α perm21).mp hav).1⟩⟩
    simpa [appendTwo_def, size_directSum, size_perm21] using h

/-- Table `table:av9-f-correspondence` verification for `n = 1..4` (`11` rows). -/
theorem table_f_correspondence_checks :
    let c1 : Composition 1 := ⟨[1], by decide, by decide⟩
    let c11 : Composition 2 := ⟨[1, 1], by decide, by decide⟩
    let c2 : Composition 2 := ⟨[2], by decide, by decide⟩
    let c111 : Composition 3 := ⟨[1, 1, 1], by decide, by decide⟩
    let c12 : Composition 3 := ⟨[1, 2], by decide, by decide⟩
    let c21 : Composition 3 := ⟨[2, 1], by decide, by decide⟩
    let c1111 : Composition 4 := ⟨[1, 1, 1, 1], by decide, by decide⟩
    let c211 : Composition 4 := ⟨[2, 1, 1], by decide, by decide⟩
    let c112 : Composition 4 := ⟨[1, 1, 2], by decide, by decide⟩
    let c121 : Composition 4 := ⟨[1, 2, 1], by decide, by decide⟩
    let c22 : Composition 4 := ⟨[2, 2], by decide, by decide⟩
    compToPopP3Perm Nat.one_pos c1 = perm1 ∧
    compToPopP3Perm (by decide) c11 = perm12 ∧
    compToPopP3Perm (by decide) c2 = perm21 ∧
    compToPopP3Perm (by decide) c111 = perm123 ∧
    compToPopP3Perm (by decide) c12 = perm132 ∧
    compToPopP3Perm (by decide) c21 = perm213 ∧
    compToPopP3Perm (by decide) c1111 = perm1234 ∧
    compToPopP3Perm (by decide) c211 = perm2134 ∧
    compToPopP3Perm (by decide) c112 = perm1243 ∧
    compToPopP3Perm (by decide) c121 = perm1324 ∧
    compToPopP3Perm (by decide) c22 = perm2143 := by
  intro c1 c11 c2 c111 c12 c21 c1111 c211 c112 c121 c22
  have hc1 : c1 = Composition.single 1 Nat.one_pos := Composition.ext rfl
  have hc2 : c2 = Composition.single 2 (by decide) := Composition.ext rfl
  have hc11 : c11 = appendOne c1 := Composition.ext (by simp [c11, c1, appendOne_blocks])
  have hc111 : c111 = appendOne c11 := Composition.ext (by simp [c111, c11, appendOne_blocks])
  have hc12 : c12 = appendTwo c1 := Composition.ext (by simp [c12, c1, appendTwo_blocks])
  have hc21 : c21 = appendOne c2 := Composition.ext (by simp [c21, c2, appendOne_blocks])
  have hc1111 : c1111 = appendOne c111 :=
    Composition.ext (by simp [c1111, c111, appendOne_blocks])
  have hc211 : c211 = appendOne c21 := Composition.ext (by simp [c211, c21, appendOne_blocks])
  have hc112 : c112 = appendTwo c11 := Composition.ext (by simp [c112, c11, appendTwo_blocks])
  have hc121 : c121 = appendOne c12 := Composition.ext (by simp [c121, c12, appendOne_blocks])
  have hc22 : c22 = appendTwo c2 := Composition.ext (by simp [c22, c2, appendTwo_blocks])
  have f1 : compToPopP3Perm Nat.one_pos c1 = perm1 := by
    rw [hc1, compToPopP3Perm_single_one]
  have f2 : compToPopP3Perm (by decide) c2 = perm21 := by
    rw [hc2, compToPopP3Perm_single_two]
  have f11 : compToPopP3Perm (by decide) c11 = perm12 := by
    rw [hc11]; erw [compToPopP3Perm_appendOne Nat.one_pos c1]; rw [f1]; decide
  have f111 : compToPopP3Perm (by decide) c111 = perm123 := by
    rw [hc111]; erw [compToPopP3Perm_appendOne (by decide) c11]; rw [f11]; decide
  have f12 : compToPopP3Perm (by decide) c12 = perm132 := by
    rw [hc12]; erw [compToPopP3Perm_appendTwo Nat.one_pos c1]; rw [f1]; decide
  have f21 : compToPopP3Perm (by decide) c21 = perm213 := by
    rw [hc21]; erw [compToPopP3Perm_appendOne (by decide) c2]; rw [f2]; decide
  have f1111 : compToPopP3Perm (by decide) c1111 = perm1234 := by
    rw [hc1111]; erw [compToPopP3Perm_appendOne (by decide) c111]; rw [f111]; decide
  have f211 : compToPopP3Perm (by decide) c211 = perm2134 := by
    rw [hc211]; erw [compToPopP3Perm_appendOne (by decide) c21]; rw [f21]; decide
  have f112 : compToPopP3Perm (by decide) c112 = perm1243 := by
    rw [hc112]; erw [compToPopP3Perm_appendTwo (by decide) c11]; rw [f11]; decide
  have f121 : compToPopP3Perm (by decide) c121 = perm1324 := by
    rw [hc121]; erw [compToPopP3Perm_appendOne (by decide) c12]; rw [f12]; decide
  have f22 : compToPopP3Perm (by decide) c22 = perm2143 := by
    rw [hc22]; erw [compToPopP3Perm_appendTwo (by decide) c2]; rw [f2]; decide
  exact ⟨f1, f11, f2, f111, f12, f21, f1111, f211, f112, f121, f22⟩

end Papers.arxiv_2101_12061
