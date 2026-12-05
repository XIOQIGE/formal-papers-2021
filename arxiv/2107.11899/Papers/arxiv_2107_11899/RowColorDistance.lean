module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron M. Adin, Yuval Roichman, "On characters
   of wreath products", arXiv:2107.11899, https://arxiv.org/abs/2107.11899, DOI:
   https://doi.org/10.5070/c62257894. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11899.RowColorSign

/-!
# Adjacent-Transposition Distance and the Lübeck–Prasad–Ayyer $r = 2$ Odd-Parts Formula

This module formalizes the minimal adjacent-transposition distance $d_r(\lambda, \varnothing)$,
its independence from the row-padding parameter $k \ge \lambda'_0$, the parity formula
$\mathrm{sign}_r(\lambda) = (-1)^{d_r(\lambda, \varnothing)}$, the benchmark computation
$d_3((5, 5, 4, 3, 1), \varnothing) = 4$, and the Lübeck–Prasad–Ayyer $r = 2$ odd-parts formula
$\mathrm{sign}_2(\lambda) = (-1)^{\mathrm{odd}(\lambda) / 2}$ from Sections 3 and 5 of Adin and
Roichman, *On characters of wreath products*.

## Main declarations

- `Papers.arxiv_2107_11899.adjTranspDist`, `Papers.arxiv_2107_11899.rowColorDist`,
  `Papers.arxiv_2107_11899.adjTranspDist_rowColorSeq_eq_rowColorDist`: minimal
  adjacent-transposition distance $d_r(\lambda, \varnothing)$ and its independence from
  $k \ge \lambda'_0$.
- `Papers.arxiv_2107_11899.rSign_eq_neg_one_pow_rowColorDist`:
  $\mathrm{sign}_r(\lambda) = (-1)^{d_r(\lambda, \varnothing)}$.
- `Papers.arxiv_2107_11899.rowColorDist_exampleDiag55431`:
  $d_3((5, 5, 4, 3, 1), \varnothing) = 4$.
- `Papers.arxiv_2107_11899.oddPartsCount`,
  `Papers.arxiv_2107_11899.even_oddPartsCount_and_rSign_two_of_hasEmptyCore`,
  `Papers.arxiv_2107_11899.even_oddPartsCount_of_hasEmptyCore_two`,
  `Papers.arxiv_2107_11899.rSign_two_eq_neg_one_pow_oddPartsCount_div_two`: evenness of
  $\mathrm{odd}(\lambda)$ and $\mathrm{sign}_2(\lambda) = (-1)^{\mathrm{odd}(\lambda) / 2}$ for
  every Young diagram $\lambda$ with empty $2$-core.

## Source correspondence

Source file: `main.tex` (Sections 3 and 5)

- `\label{def.distance}`: `Papers.arxiv_2107_11899.adjTranspDist`,
  `Papers.arxiv_2107_11899.rowColorDist`,
  `Papers.arxiv_2107_11899.adjTranspDist_rowColorSeq_eq_rowColorDist`.
- `\label{ex:distance}`: `Papers.arxiv_2107_11899.rowColorDist_exampleDiag55431`.
- `\label{lem:sign2}`: `Papers.arxiv_2107_11899.rSign_eq_neg_one_pow_rowColorDist`.
- `\label{cor:Ayyer}`: `Papers.arxiv_2107_11899.oddPartsCount`,
  `Papers.arxiv_2107_11899.even_oddPartsCount_and_rSign_two_of_hasEmptyCore`,
  `Papers.arxiv_2107_11899.even_oddPartsCount_of_hasEmptyCore_two`,
  `Papers.arxiv_2107_11899.rSign_two_eq_neg_one_pow_oddPartsCount_div_two`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11899

/-! ### Minimal adjacent-transposition distance $d_r(\lambda, \varnothing)$ -/

/-- Minimal number of adjacent transpositions of distinct values needed to transform $u$ into $v$
when `u.Perm v` (and $0$ otherwise). -/
noncomputable def adjTranspDist (u v : List ℕ) : ℕ := by
  classical exact if h : ∃ m, AdjSwapPathLen m u v then Nat.find h else 0

/-- Definitional formula for `adjTranspDist`. -/
theorem adjTranspDist_def (u v : List ℕ) :
    adjTranspDist u v =
      @dite _ (∃ m, AdjSwapPathLen m u v) (Classical.propDecidable _)
        (@Nat.find _ (Classical.decPred _)) (fun _ ↦ 0) :=
  rfl

/-- Whenever `u.Perm v`, there exists an adjacent distinct-value swap path of length
`adjTranspDist u v` from $u$ to $v$. -/
theorem adjSwapPathLen_adjTranspDist {u v : List ℕ} (hperm : u.Perm v) :
    AdjSwapPathLen (adjTranspDist u v) u v := by
  classical
  have hex : ∃ m, AdjSwapPathLen m u v := exists_adjSwapPathLen_of_perm hperm
  rw [adjTranspDist_def, dite_eq_left hex]
  exact Nat.find_spec hex

/-- Minimality of `adjTranspDist`: any adjacent distinct-value swap path from $u$ to $v$ has
length at least `adjTranspDist u v`. -/
theorem adjTranspDist_le {m : ℕ} {u v : List ℕ} (h : AdjSwapPathLen m u v) :
    adjTranspDist u v ≤ m := by
  classical
  have hex : ∃ m, AdjSwapPathLen m u v := ⟨m, h⟩
  rw [adjTranspDist_def, dite_eq_left hex]
  exact Nat.find_min' hex h

/-- The adjacent-transposition distance from a list $u$ to itself is $0$. -/
@[simp, grind =]
theorem adjTranspDist_self (u : List ℕ) : adjTranspDist u u = 0 :=
  Nat.le_zero.mp (adjTranspDist_le (AdjSwapPathLen.refl u))

private def dropLastZero : List ℕ → List ℕ
  | [] => []
  | a :: l => if 0 ∈ l then a :: dropLastZero l else if a = 0 then l else a :: l

private theorem dropLastZero_append_zero (l : List ℕ) :
    dropLastZero (l ++ [0]) = l := by
  induction l with
  | nil => simp [dropLastZero]
  | cons a l ih =>
    simp [dropLastZero, ih]

private theorem dropLastZero_adjSwap {u v : List ℕ} (h : IsDistinctAdjSwap u v) :
    dropLastZero u = dropLastZero v ∨ IsDistinctAdjSwap (dropLastZero u) (dropLastZero v) := by
  obtain ⟨l₁, a, b, l₂, hne, rfl, rfl⟩ := (isDistinctAdjSwap_iff_append u v).mp h
  clear h
  induction l₁ with
  | nil =>
    simp only [List.nil_append]
    by_cases h0 : 0 ∈ l₂
    · right
      have h0b : 0 ∈ b :: l₂ := List.mem_cons_of_mem b h0
      have h0a : 0 ∈ a :: l₂ := List.mem_cons_of_mem a h0
      simp only [dropLastZero, h0b, h0a, h0, ↓reduceIte]
      exact (isDistinctAdjSwap_iff_append _ _).mpr ⟨[], a, b, dropLastZero l₂, hne, rfl, rfl⟩
    · by_cases ha0 : a = 0
      · subst ha0
        left
        have h0b : 0 ∉ b :: l₂ := by simp [h0, hne]
        have h0a : 0 ∈ 0 :: l₂ := by simp
        simp [dropLastZero, h0b, h0a, h0]
      · by_cases hb0 : b = 0
        · subst hb0
          left
          have h0b : 0 ∈ 0 :: l₂ := by simp
          have h0a : 0 ∉ a :: l₂ := by simp [h0, Ne.symm hne]
          simp [dropLastZero, h0b, h0a, h0]
        · right
          have h0b : 0 ∉ b :: l₂ := by simp [h0, Ne.symm hb0]
          have h0a : 0 ∉ a :: l₂ := by simp [h0, Ne.symm ha0]
          simp only [dropLastZero, h0b, h0a, ha0, hb0, ↓reduceIte]
          exact (isDistinctAdjSwap_iff_append _ _).mpr ⟨[], a, b, l₂, hne, rfl, rfl⟩
  | cons c l₁ ih =>
    simp only [List.cons_append]
    have hmem_iff : 0 ∈ l₁ ++ a :: b :: l₂ ↔ 0 ∈ l₁ ++ b :: a :: l₂ := by
      simp [or_left_comm]
    by_cases h0 : 0 ∈ l₁ ++ a :: b :: l₂
    · have h0' : 0 ∈ l₁ ++ b :: a :: l₂ := hmem_iff.mp h0
      simp only [dropLastZero, h0, h0', ↓reduceIte]
      rcases ih with heq | hadj
      · left; exact congrArg (c :: ·) heq
      · right
        obtain ⟨k₁, x, y, k₂, hxy, hk1, hk2⟩ := (isDistinctAdjSwap_iff_append _ _).mp hadj
        exact (isDistinctAdjSwap_iff_append _ _).mpr ⟨c :: k₁, x, y, k₂, hxy,
          by simp [hk1], by simp [hk2]⟩
    · have h0' : 0 ∉ l₁ ++ b :: a :: l₂ := fun h ↦ h0 (hmem_iff.mpr h)
      simp only [dropLastZero, h0, h0', ↓reduceIte]
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]
        right
        exact (isDistinctAdjSwap_iff_append _ _).mpr ⟨l₁, a, b, l₂, hne, rfl, rfl⟩
      · simp only [hc0, ↓reduceIte]
        right
        exact (isDistinctAdjSwap_iff_append _ _).mpr ⟨c :: l₁, a, b, l₂, hne, rfl, rfl⟩

private theorem adjSwapPathLen_dropLastZero {m : ℕ} {u v : List ℕ} (h : AdjSwapPathLen m u v) :
    ∃ m' ≤ m, AdjSwapPathLen m' (dropLastZero u) (dropLastZero v) := by
  induction h with
  | refl u => exact ⟨0, le_rfl, AdjSwapPathLen.refl _⟩
  | step hstep _ ih =>
    obtain ⟨m', hm', hpath⟩ := ih
    rcases dropLastZero_adjSwap hstep with heq | hadj
    · exact ⟨m', by omega, heq ▸ hpath⟩
    · exact ⟨m' + 1, by omega, AdjSwapPathLen.step hadj hpath⟩

private theorem adjSwapPathLen_map_sub_mod {r : ℕ} (hr : 0 < r) {u v : List ℕ}
    (hu : ∀ x ∈ u, x < r) {m : ℕ} (h : AdjSwapPathLen m u v) :
    AdjSwapPathLen m (u.map (fun y ↦ (y + r - 1) % r)) (v.map (fun y ↦ (y + r - 1) % r)) := by
  induction h with
  | refl _ => exact AdjSwapPathLen.refl _
  | @step m u w v hstep hrest ih =>
    have hw : ∀ x ∈ w, x < r := fun x hx ↦ hu x ((isDistinctAdjSwap_perm hstep).mem_iff.mp hx)
    obtain ⟨l₁, a, b, l₂, hne, rfl, rfl⟩ := (isDistinctAdjSwap_iff_append u w).mp hstep
    have ha : a < r := hu a (by simp)
    have hb : b < r := hu b (by simp)
    have hne' : (a + r - 1) % r ≠ (b + r - 1) % r := by
      intro heq
      have hmod : ∀ x < r, (x + r - 1) % r = if x = 0 then r - 1 else x - 1 := by
        intro x hx
        rcases eq_or_ne x 0 with rfl | hx0
        · rw [ite_eq_left rfl, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [ite_eq_right hx0, show x + r - 1 = (x - 1) + r by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod a ha, hmod b hb] at heq
      split_ifs at heq <;> omega
    have hstep' : IsDistinctAdjSwap
        ((l₁ ++ a :: b :: l₂).map (fun y ↦ (y + r - 1) % r))
        ((l₁ ++ b :: a :: l₂).map (fun y ↦ (y + r - 1) % r)) := by
      rw [isDistinctAdjSwap_iff_append]
      refine ⟨l₁.map (fun y ↦ (y + r - 1) % r), (a + r - 1) % r, (b + r - 1) % r,
        l₂.map (fun y ↦ (y + r - 1) % r), hne', ?_, ?_⟩ <;> simp
    exact AdjSwapPathLen.step hstep' (ih hw)

/-- Padding by one zero row ($x \mapsto (x + 1) \bmod r$ and appending $0$) preserves
`adjTranspDist`. -/
theorem adjTranspDist_map_add_mod_append_zero {r : ℕ} (hr : 0 < r) {u v : List ℕ}
    (hu : ∀ x ∈ u, x < r) (hperm : u.Perm v) :
    adjTranspDist (u.map (fun x ↦ (x + 1) % r) ++ [0])
      (v.map (fun x ↦ (x + 1) % r) ++ [0]) = adjTranspDist u v := by
  have hv : ∀ x ∈ v, x < r := fun x hx ↦ hu x ((hperm.mem_iff.mpr hx : x ∈ u))
  refine le_antisymm ?_ ?_
  · exact adjTranspDist_le (adjSwapPathLen_map_add_mod_append_zero hu
      (adjSwapPathLen_adjTranspDist hperm))
  · have hperm' : (u.map (fun x ↦ (x + 1) % r) ++ [0]).Perm
        (v.map (fun x ↦ (x + 1) % r) ++ [0]) :=
      (hperm.map _).append_right [0]
    obtain ⟨m', hm', hpath⟩ := adjSwapPathLen_dropLastZero (adjSwapPathLen_adjTranspDist hperm')
    rw [dropLastZero_append_zero, dropLastZero_append_zero] at hpath
    have hu' : ∀ y ∈ u.map (fun x ↦ (x + 1) % r), y < r := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      exact Nat.mod_lt _ hr
    have hpath_back := adjSwapPathLen_map_sub_mod hr hu' hpath
    have hinv_map : ∀ w : List ℕ, (∀ x ∈ w, x < r) →
        (w.map (fun x ↦ (x + 1) % r)).map (fun y ↦ (y + r - 1) % r) = w := by
      intro w hw
      rw [List.map_map]
      have hcongr : List.map ((fun y ↦ (y + r - 1) % r) ∘ fun x ↦ (x + 1) % r) w =
          List.map id w := by
        refine List.map_congr_left fun x hx ↦ ?_
        have hxlt : x < r := hw x hx
        dsimp only [Function.comp_apply, id_eq]
        rcases eq_or_ne (x + 1) r with hxr | hxr
        · rw [hxr, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : x + 1 < r), show x + 1 + r - 1 = x + r by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
      exact hcongr.trans (List.map_id w)
    rw [hinv_map u hu, hinv_map v hv] at hpath_back
    exact (adjTranspDist_le hpath_back).trans hm'

/-- The **adjacent-transposition distance** $d_r(\lambda, \varnothing)$, defined as the minimal
number of adjacent transpositions of distinct values needed to transform $a^{(\lambda'_0)}(\lambda)$
into $a^{(\lambda'_0)}(\varnothing)$. -/
noncomputable def rowColorDist (r : ℕ) (lam : YoungDiagram) : ℕ :=
  adjTranspDist (rowColorSeq r (lam.colLen 0) lam) (rowColorSeq r (lam.colLen 0) ⊥)

/-- Definitional formula for `rowColorDist`. -/
theorem rowColorDist_def (r : ℕ) (lam : YoungDiagram) :
    rowColorDist r lam =
      adjTranspDist (rowColorSeq r (lam.colLen 0) lam) (rowColorSeq r (lam.colLen 0) ⊥) :=
  rfl

/-- **Independence of $d_r(\lambda, \varnothing)$ from $k \ge \lambda'_0$**: for any `lam` with
empty $r$-core and any $k \ge \lambda'_0$, the minimal adjacent-transposition distance between
$a^{(k)}(\lambda)$ and $a^{(k)}(\varnothing)$ equals `rowColorDist r lam`. -/
theorem adjTranspDist_rowColorSeq_eq_rowColorDist {r k : ℕ} {lam : YoungDiagram}
    (hcore : HasEmptyCore r lam) (hk : lam.colLen 0 ≤ k) :
    adjTranspDist (rowColorSeq r k lam) (rowColorSeq r k ⊥) = rowColorDist r lam := by
  have hr : 0 < r := hcore.1
  obtain ⟨d, rfl⟩ : ∃ d, k = lam.colLen 0 + d := ⟨k - lam.colLen 0, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    have hk' : lam.colLen 0 ≤ lam.colLen 0 + d := Nat.le_add_right _ _
    have hbot' : (⊥ : YoungDiagram).colLen 0 ≤ lam.colLen 0 + d := by simp
    have hu : ∀ x ∈ rowColorSeq r (lam.colLen 0 + d) lam, x < r := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [getElem_rowColorSeq]; exact Nat.mod_lt _ hr
    rw [← Nat.add_assoc, rowColorSeq_succ hr hk', rowColorSeq_succ hr hbot',
      adjTranspDist_map_add_mod_append_zero hr hu (perm_rowColorSeq_of_hasEmptyCore hcore hk'),
      ih hk']

/-- **Adjacent-transposition parity formula for $\mathrm{sign}_r$**: for every Young diagram
`lam` with empty $r$-core, $\mathrm{sign}_r(\lambda) = (-1)^{d_r(\lambda, \varnothing)}$. -/
theorem rSign_eq_neg_one_pow_rowColorDist {r : ℕ} {lam : YoungDiagram}
    (hcore : HasEmptyCore r lam) :
    rSign r lam = (-1 : ℤ) ^ rowColorDist r lam := by
  have hperm := perm_rowColorSeq_of_hasEmptyCore hcore le_rfl
  have hpath := adjSwapPathLen_adjTranspDist hperm
  have hs := neg_one_pow_eq_of_adjSwapPathLen hpath
  rw [rSign_def, rSignK_eq_neg_one_zpow, rInvNum_def, rInvNum_def, ← hs]
  rfl

private def tagRankAux (seen : ℕ → ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => (a, seen a) :: tagRankAux (fun x ↦ if x = a then seen a + 1 else seen x) l

private def tagRank (w : List ℕ) : List (ℕ × ℕ) :=
  tagRankAux (fun _ ↦ 0) w

private theorem tagRank_adjSwap {u v : List ℕ} (h : IsDistinctAdjSwap u v) :
    ∃ (t₁ : List (ℕ × ℕ)) (p q : ℕ × ℕ) (t₂ : List (ℕ × ℕ)),
      tagRank u = t₁ ++ p :: q :: t₂ ∧ tagRank v = t₁ ++ q :: p :: t₂ := by
  obtain ⟨l₁, a, b, l₂, hne, rfl, rfl⟩ := (isDistinctAdjSwap_iff_append u v).mp h
  suffices H : ∀ (seen : ℕ → ℕ) (l₁ : List ℕ),
      ∃ (t₁ : List (ℕ × ℕ)) (p q : ℕ × ℕ) (t₂ : List (ℕ × ℕ)),
        tagRankAux seen (l₁ ++ a :: b :: l₂) = t₁ ++ p :: q :: t₂ ∧
        tagRankAux seen (l₁ ++ b :: a :: l₂) = t₁ ++ q :: p :: t₂ from
    H (fun _ ↦ 0) l₁
  intro seen l₁
  induction l₁ generalizing seen with
  | nil =>
    simp only [List.nil_append, tagRankAux, ite_eq_right hne, ite_eq_right hne.symm]
    have hseen : (fun x ↦ if x = b then seen b + 1 else if x = a then seen a + 1 else seen x) =
        (fun x ↦ if x = a then seen a + 1 else if x = b then seen b + 1 else seen x) := by
      funext x
      by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [hxa, hxb, hne, hne.symm]
    refine ⟨[], (a, seen a), (b, seen b), _, ?_, rfl⟩
    rw [hseen]; rfl
  | cons c l₁ ih =>
    obtain ⟨t₁, p, q, t₂, h1, h2⟩ := ih (fun x ↦ if x = c then seen c + 1 else seen x)
    exact ⟨(c, seen c) :: t₁, p, q, t₂, by simp [tagRankAux, h1], by simp [tagRankAux, h2]⟩

private def pairInvCount (l target : List (ℕ × ℕ)) : ℕ :=
  ((Finset.univ : Finset (Fin l.length × Fin l.length)).filter
    fun p ↦ p.1 < p.2 ∧ target.idxOf l[p.2] < target.idxOf l[p.1]).card

private theorem pairInvCount_adjSwap_le {l₁ l₂ : List (ℕ × ℕ)} {t₁ : List (ℕ × ℕ)}
    {p q : ℕ × ℕ} {t₂ : List (ℕ × ℕ)} (hl₁ : l₁ = t₁ ++ p :: q :: t₂)
    (hl₂ : l₂ = t₁ ++ q :: p :: t₂) (target : List (ℕ × ℕ)) :
    pairInvCount l₁ target ≤ pairInvCount l₂ target + 1 := by
  subst hl₁ hl₂
  let i := t₁.length
  have hi : i + 1 < (t₁ ++ p :: q :: t₂).length := by simp [i]
  have hi0 : t₁.length < (t₁ ++ p :: q :: t₂).length := by simp
  have hi1 : t₁.length + 1 < (t₁ ++ p :: q :: t₂).length := by simp
  have hlen : (t₁ ++ q :: p :: t₂).length = (t₁ ++ p :: q :: t₂).length := by simp
  let idx₁ : Fin (t₁ ++ p :: q :: t₂).length := ⟨i, by omega⟩
  let idx₂ : Fin (t₁ ++ p :: q :: t₂).length := ⟨i + 1, hi⟩
  let τ : Fin (t₁ ++ p :: q :: t₂).length ≃ Fin (t₁ ++ p :: q :: t₂).length := Equiv.swap idx₁ idx₂
  have hget : ∀ k : Fin (t₁ ++ p :: q :: t₂).length,
      (t₁ ++ q :: p :: t₂)[k.1]'(by rw [hlen]; exact k.2) =
        (t₁ ++ p :: q :: t₂)[(τ k).1]'(τ k).2 := by
    intro k
    dsimp only [τ, idx₁, idx₂, i]
    rcases lt_trichotomy k.1 t₁.length with hlt | heq | hgt
    · have hne1 : k ≠ ⟨t₁.length, hi0⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : k ≠ ⟨t₁.length + 1, hi1⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2,
        List.getElem_append_left hlt, List.getElem_append_left hlt]
    · have hk1 : k = ⟨t₁.length, hi0⟩ := Fin.ext heq
      rw [hk1, Equiv.swap_apply_left]; simp
    · rcases eq_or_ne k.1 (t₁.length + 1) with heq2 | hne2
      · have hk2 : k = ⟨t₁.length + 1, hi1⟩ := Fin.ext heq2
        rw [hk2, Equiv.swap_apply_right]; simp
      · have hne1 : k ≠ ⟨t₁.length, hi0⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hne2' : k ≠ ⟨t₁.length + 1, hi1⟩ := fun h ↦ hne2 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2',
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        obtain ⟨r, hr⟩ : ∃ r, k.1 - t₁.length = r + 2 := ⟨k.1 - t₁.length - 2, by omega⟩
        simp only [hr, List.getElem_cons_succ]
  let e : (Fin (t₁ ++ p :: q :: t₂).length × Fin (t₁ ++ p :: q :: t₂).length) ≃
      (Fin (t₁ ++ q :: p :: t₂).length × Fin (t₁ ++ q :: p :: t₂).length) :=
    (τ.prodCongr τ).trans ((finCongr hlen).symm.prodCongr (finCongr hlen).symm)
  let S₁ := (Finset.univ : Finset (Fin (t₁ ++ p :: q :: t₂).length ×
      Fin (t₁ ++ p :: q :: t₂).length)).filter fun r ↦ r.1 < r.2 ∧
    target.idxOf (t₁ ++ p :: q :: t₂)[r.2] < target.idxOf (t₁ ++ p :: q :: t₂)[r.1]
  let S₂ := (Finset.univ : Finset (Fin (t₁ ++ q :: p :: t₂).length ×
      Fin (t₁ ++ q :: p :: t₂).length)).filter fun r ↦ r.1 < r.2 ∧
    target.idxOf (t₁ ++ q :: p :: t₂)[r.2] < target.idxOf (t₁ ++ q :: p :: t₂)[r.1]
  let r₀ : Fin (t₁ ++ p :: q :: t₂).length × Fin (t₁ ++ p :: q :: t₂).length := (idx₁, idx₂)
  have hmaps : Set.MapsTo e (S₁.erase r₀) S₂ := by
    intro r hr
    obtain ⟨hrne, hr_in⟩ := Finset.mem_erase.mp hr
    obtain ⟨hr12, hrval⟩ := (Finset.mem_filter.mp hr_in).2
    have hrne' : ¬ (r.1.1 = i ∧ r.2.1 = i + 1) := fun ⟨h1, h2⟩ ↦
      hrne (Prod.ext (Fin.ext h1) (Fin.ext h2))
    have he1 : ((e r).1 : ℕ) = (τ r.1).1 := rfl
    have he2 : ((e r).2 : ℕ) = (τ r.2).1 := rfl
    have hord : (e r).1 < (e r).2 := by
      rw [Fin.lt_def, he1, he2]
      by_cases ha1 : r.1 = idx₁
      · have h1v : r.1.1 = i := congrArg Fin.val ha1
        have hb1 : r.2 ≠ idx₂ := fun h ↦ hrne' ⟨h1v, congrArg Fin.val h⟩
        have hb0 : r.2 ≠ idx₁ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp only [idx₁] at this; omega
        have hτ1 : (τ r.1).1 = i + 1 := by rw [ha1]; dsimp only [τ]; rw [Equiv.swap_apply_left]
        have hτ2 : (τ r.2).1 = r.2.1 := by dsimp only [τ]; rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]
        have : r.1.1 < r.2.1 := hr12; omega
      · by_cases ha2 : r.1 = idx₂
        · have h1v : r.1.1 = i + 1 := congrArg Fin.val ha2
          have hb1 : r.2 ≠ idx₁ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [idx₁] at this
            have : r.1.1 < r.2.1 := hr12; omega
          have hb2 : r.2 ≠ idx₂ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [idx₂] at this
            have : r.1.1 < r.2.1 := hr12; omega
          have hτ1 : (τ r.1).1 = i := by rw [ha2]; dsimp only [τ]; rw [Equiv.swap_apply_right]
          have hτ2 : (τ r.2).1 = r.2.1 := by
            dsimp only [τ]; rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]
          have : r.1.1 < r.2.1 := hr12; omega
        · by_cases hb1 : r.2 = idx₁
          · have h2v : r.2.1 = i := congrArg Fin.val hb1
            have hτ1 : (τ r.1).1 = r.1.1 := by
              dsimp only [τ]; rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
            have hτ2 : (τ r.2).1 = i + 1 := by rw [hb1]; dsimp only [τ]; rw [Equiv.swap_apply_left]
            have : r.1.1 < r.2.1 := hr12; omega
          · by_cases hb2 : r.2 = idx₂
            · have h2v : r.2.1 = i + 1 := congrArg Fin.val hb2
              have hτ1 : (τ r.1).1 = r.1.1 := by
                dsimp only [τ]; rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
              have hτ2 : (τ r.2).1 = i := by rw [hb2]; dsimp only [τ]; rw [Equiv.swap_apply_right]
              have : r.1.1 < r.2.1 := hr12; omega
            · have hτ1 : (τ r.1).1 = r.1.1 := by
                dsimp only [τ]; rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
              have hτ2 : (τ r.2).1 = r.2.1 := by
                dsimp only [τ]; rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]
              have : r.1.1 < r.2.1 := hr12; omega
    have hg1 : (t₁ ++ q :: p :: t₂)[(e r).1] = (t₁ ++ p :: q :: t₂)[r.1] := by
      have h := hget (τ r.1); dsimp only [τ] at h; rw [Equiv.swap_apply_self] at h; exact h
    have hg2 : (t₁ ++ q :: p :: t₂)[(e r).2] = (t₁ ++ p :: q :: t₂)[r.2] := by
      have h := hget (τ r.2); dsimp only [τ] at h; rw [Equiv.swap_apply_self] at h; exact h
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hord, ?_⟩
    rw [hg1, hg2]
    exact hrval
  have hle_erase : (S₁.erase r₀).card ≤ S₂.card :=
    Finset.card_le_card_of_injOn e hmaps (fun _ _ _ _ h ↦ e.injective h)
  rw [pairInvCount, pairInvCount]
  change S₁.card ≤ S₂.card + 1
  by_cases hr₀ : r₀ ∈ S₁
  · have := Finset.card_erase_add_one hr₀; omega
  · rw [Finset.erase_eq_of_notMem hr₀] at hle_erase; omega

private theorem pairInvCount_tagRank_le_of_adjSwapPathLen {m : ℕ} {w v : List ℕ}
    (h : AdjSwapPathLen m w v) :
    pairInvCount (tagRank w) (tagRank v) ≤ m + pairInvCount (tagRank v) (tagRank v) := by
  induction h with
  | refl v => simp
  | @step m u w v hstep _ ih =>
    obtain ⟨t₁, p, q, t₂, hu, hw⟩ := tagRank_adjSwap hstep
    have h1 := pairInvCount_adjSwap_le hu hw (tagRank v)
    omega

/-- Explicit distance computation for $\lambda = (5, 5, 4, 3, 1)$ and $r = 3$:
$d_3(\lambda, \varnothing) = 4$. -/
theorem rowColorDist_exampleDiag55431 : rowColorDist 3 exampleDiag55431 = 4 := by
  rw [rowColorDist_def, colLen_zero_exampleDiag55431, rowColorSeq_exampleDiag55431,
    rowColorSeq_bot_five]
  refine le_antisymm ?_ ?_
  · have hs1 : IsDistinctAdjSwap [0, 2, 0, 1, 1] [0, 2, 1, 0, 1] :=
      ⟨2, by decide, by decide, by decide⟩
    have hs2 : IsDistinctAdjSwap [0, 2, 1, 0, 1] [0, 1, 2, 0, 1] :=
      ⟨1, by decide, by decide, by decide⟩
    have hs3 : IsDistinctAdjSwap [0, 1, 2, 0, 1] [1, 0, 2, 0, 1] :=
      ⟨0, by decide, by decide, by decide⟩
    have hs4 : IsDistinctAdjSwap [1, 0, 2, 0, 1] [1, 0, 2, 1, 0] :=
      ⟨3, by decide, by decide, by decide⟩
    exact adjTranspDist_le (AdjSwapPathLen.step hs1 (AdjSwapPathLen.step hs2
      (AdjSwapPathLen.step hs3 (AdjSwapPathLen.step hs4 (AdjSwapPathLen.refl _)))))
  · have hperm : ([0, 2, 0, 1, 1] : List ℕ).Perm [1, 0, 2, 1, 0] := by decide
    have hrel := pairInvCount_tagRank_le_of_adjSwapPathLen (adjSwapPathLen_adjTranspDist hperm)
    have h4 : pairInvCount (tagRank [0, 2, 0, 1, 1]) (tagRank [1, 0, 2, 1, 0]) = 4 := by decide
    have h0 : pairInvCount (tagRank [1, 0, 2, 1, 0]) (tagRank [1, 0, 2, 1, 0]) = 0 := by decide
    omega

/-! ### Lübeck–Prasad–Ayyer $r = 2$ odd-parts formula -/

/-- Number of odd parts $\mathrm{odd}(\lambda)$ of a Young diagram `lam`. -/
def oddPartsCount (lam : YoungDiagram) : ℕ :=
  ((Finset.range (lam.colLen 0)).filter fun i ↦ Odd (lam.rowLen i)).card

/-- Definitional formula for `oddPartsCount`. -/
theorem oddPartsCount_def (lam : YoungDiagram) :
    oddPartsCount lam = ((Finset.range (lam.colLen 0)).filter fun i ↦ Odd (lam.rowLen i)).card :=
  rfl

/-- The empty Young diagram $\bot$ has $0$ odd parts. -/
@[simp, grind =]
theorem oddPartsCount_bot : oddPartsCount ⊥ = 0 := by
  simp [oddPartsCount]

private theorem oddPartsCount_eq_card_filter_range {lam : YoungDiagram} {N : ℕ}
    (hN : lam.colLen 0 ≤ N) :
    oddPartsCount lam = ((Finset.range N).filter fun i ↦ Odd (lam.rowLen i)).card := by
  rw [oddPartsCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hi, hodd⟩ ↦ ⟨hi.trans_le hN, hodd⟩, fun ⟨hi, hodd⟩ ↦ ⟨?_, hodd⟩⟩
  by_contra hge
  rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hge)] at hodd
  exact Nat.not_odd_zero hodd

private theorem oddPartsCount_domino_step {lam lam' : YoungDiagram} {a b : ℕ}
    (hrim : lam.IsRimHook lam') (hcard : lam'.card + 2 = lam.card)
    (hrows : lam.rimHookRows lam' = Finset.Icc a b) :
    (b = a ∧ oddPartsCount lam = oddPartsCount lam') ∨
      (b = a + 1 ∧
        (∀ (ha : a < (rowColorSeq 2 (lam.colLen 0) lam).length)
          (ha1 : a + 1 < (rowColorSeq 2 (lam.colLen 0) lam).length),
          (rowColorSeq 2 (lam.colLen 0) lam)[a] = (rowColorSeq 2 (lam.colLen 0) lam)[a + 1] →
            oddPartsCount lam = oddPartsCount lam') ∧
        (∀ (ha : a < (rowColorSeq 2 (lam.colLen 0) lam).length)
          (ha1 : a + 1 < (rowColorSeq 2 (lam.colLen 0) lam).length),
          (rowColorSeq 2 (lam.colLen 0) lam)[a] ≠ (rowColorSeq 2 (lam.colLen 0) lam)[a + 1] →
            oddPartsCount lam = oddPartsCount lam' + 2 ∨
              oddPartsCount lam' = oddPartsCount lam + 2)) := by
  have hab : a ≤ b := hrim.le_of_rimHookRows_eq_Icc hrows
  have hheight := hrim.card_add_rimHookHeight_lt
  rw [YoungDiagram.rimHookHeight_eq_sub hrows] at hheight
  have hba : b = a ∨ b = a + 1 := by omega
  let N := lam.colLen 0 + 2
  have hN1 : lam.colLen 0 ≤ N := by omega
  have hN2 : lam'.colLen 0 ≤ N := (YoungDiagram.colLen_le_of_le hrim.le 0).trans hN1
  rw [oddPartsCount_eq_card_filter_range hN1, oddPartsCount_eq_card_filter_range hN2]
  rcases hba with hba_eq | hba_eq
  · left
    rw [hba_eq] at hrows
    refine ⟨hba_eq, ?_⟩
    have hrow_a : lam.rowLen a = lam'.rowLen a + 2 := by
      have hlen := hrim.card_add_rowLen hrows; omega
    have hrow_ne : ∀ i ≠ a, lam'.rowLen i = lam.rowLen i := fun i hi ↦
      YoungDiagram.rowLen_eq_of_notMem_rimHookRows hrim.le (by rw [hrows, Finset.mem_Icc]; omega)
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun _ ↦ ?_
    rcases eq_or_ne i a with rfl | hne
    · rw [hrow_a]
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
    · rw [hrow_ne i hne]
  · right
    rw [hba_eq] at hrows
    refine ⟨hba_eq, ?_⟩
    have hsucc := hrim.rowLen_succ a
      (YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hrows le_rfl (by omega))
      (YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hrows (by omega) le_rfl)
    have hlen := hrim.card_add_rowLen hrows
    have hrow_a : lam.rowLen a = lam'.rowLen (a + 1) + 1 := by omega
    have hrow_ne : ∀ i, i ≠ a → i ≠ a + 1 → lam'.rowLen i = lam.rowLen i := fun i h1 h2 ↦
      YoungDiagram.rowLen_eq_of_notMem_rimHookRows hrim.le
        (by rw [hrows, Finset.mem_Icc]; omega)
    have hb_col : a + 1 < lam.colLen 0 := hrim.lt_colLen_of_rimHookRows_eq_Icc hrows
    have hsplit : ∀ (μ : YoungDiagram),
        ((Finset.range N).filter fun i ↦ Odd (μ.rowLen i)).card =
        (({a, a + 1} : Finset ℕ).filter fun i ↦ Odd (μ.rowLen i)).card +
        ((Finset.range N \ {a, a + 1}).filter fun i ↦ Odd (μ.rowLen i)).card := by
      intro μ
      have hsub : ({a, a + 1} : Finset ℕ) ⊆ Finset.range N := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; omega
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_sdiff_self_right)]
      congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      refine ⟨fun ⟨hxN, hodd⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hx2 : x ∈ ({a, a + 1} : Finset ℕ)
        · exact Or.inl ⟨hx2, hodd⟩
        · exact Or.inr ⟨⟨hxN, hx2⟩, hodd⟩
      · rcases h with ⟨hx2, hodd⟩ | ⟨⟨hxN, _⟩, hodd⟩
        · exact ⟨hsub hx2, hodd⟩
        · exact ⟨hxN, hodd⟩
    have hrest : ((Finset.range N \ {a, a + 1}).filter fun i ↦ Odd (lam.rowLen i)).card =
        ((Finset.range N \ {a, a + 1}).filter fun i ↦ Odd (lam'.rowLen i)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or]
      exact and_congr_right fun ⟨_, h1, h2⟩ ↦ by rw [hrow_ne i h1 h2]
    have hpair : ∀ (μ : YoungDiagram),
        (({a, a + 1} : Finset ℕ).filter fun i ↦ Odd (μ.rowLen i)).card =
        (if Odd (μ.rowLen a) then 1 else 0) + (if Odd (μ.rowLen (a + 1)) then 1 else 0) := by
      intro μ
      rw [Finset.filter_insert, Finset.filter_singleton]
      split_ifs with h1 h2 h2 <;> simp
    have hshift_eq : lam.colLen 0 - 1 - a = (lam.colLen 0 - 1 - (a + 1)) + 1 := by omega
    set x := lam'.rowLen a
    set y := lam'.rowLen (a + 1)
    refine ⟨fun _ _ heq_col ↦ ?_, fun _ _ hne_col ↦ ?_⟩
    · simp only [getElem_rowColorSeq] at heq_col
      rw [hrow_a, hsucc, hshift_eq] at heq_col
      rw [hsplit lam, hsplit lam', hrest, hpair lam, hpair lam', hrow_a, hsucc]
      change (if Odd (y + 1) then 1 else 0) + (if Odd (x + 1) then 1 else 0) + _ =
        (if Odd x then 1 else 0) + (if Odd y then 1 else 0) + _
      rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy
      · exfalso; obtain ⟨kx, hkx⟩ := hx; obtain ⟨ky, hky⟩ := hy; omega
      · simp [Nat.not_odd_iff_even.mpr hx, hy, Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hx)]
      · simp [hx, Nat.not_odd_iff_even.mpr hy, Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hy)]
      · exfalso; obtain ⟨kx, hkx⟩ := hx; obtain ⟨ky, hky⟩ := hy; omega
    · simp only [getElem_rowColorSeq] at hne_col
      rw [hrow_a, hsucc, hshift_eq] at hne_col
      rw [hsplit lam, hsplit lam', hrest, hpair lam, hpair lam', hrow_a, hsucc]
      rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy
      · left
        have hx0 : ¬ Odd x := Nat.not_odd_iff_even.mpr hx
        have hy0 : ¬ Odd y := Nat.not_odd_iff_even.mpr hy
        have hx1 : Odd (x + 1) := Nat.odd_add_one.mpr hx0
        have hy1 : Odd (y + 1) := Nat.odd_add_one.mpr hy0
        rw [ite_eq_left hy1, ite_eq_left hx1, ite_eq_right hx0, ite_eq_right hy0]
        omega
      · exfalso; obtain ⟨kx, hkx⟩ := hx; obtain ⟨ky, hky⟩ := hy; omega
      · exfalso; obtain ⟨kx, hkx⟩ := hx; obtain ⟨ky, hky⟩ := hy; omega
      · right
        have hx1 : ¬ Odd (x + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr hx
        have hy1 : ¬ Odd (y + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr hy
        rw [ite_eq_right hy1, ite_eq_right hx1, ite_eq_left hx, ite_eq_left hy]
        omega

private theorem even_oddPartsCount_and_rSign_two_aux :
    ∀ (n : ℕ) (lam : YoungDiagram),
      lam.card = n → HasEmptyCore 2 lam →
        Even (oddPartsCount lam) ∧ rSign 2 lam = (-1 : ℤ) ^ (oddPartsCount lam / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lam hcard hcore
    by_cases hbot : lam = ⊥
    · subst hbot; simp
    · obtain ⟨lam', hrim, hcard', hcore'⟩ := exists_rimHook_of_hasEmptyCore_ne_bot hcore hbot
      obtain ⟨a, b, _, hrows⟩ := hrim.exists_rimHookRows_eq_Icc
      obtain ⟨hev', hsign'⟩ := ih lam'.card (by omega) lam' rfl hcore'
      set k := lam.colLen 0
      have hk' : lam'.colLen 0 ≤ k := YoungDiagram.colLen_le_of_le hrim.le 0
      have hshift := rowColorSeq_removeRimHook_eq_cyclicShiftLeft (by decide : 0 < 2)
        hrim hcard' hrows le_rfl
      have hrSign_k : rSign 2 lam' = rSignK 2 k lam' := (rSignK_eq_rSign hcore' hk').symm
      rcases oddPartsCount_domino_step hrim hcard' hrows with ⟨rfl, hodd⟩ | ⟨rfl, hsame, hdiff⟩
      · have hseq_eq : rowColorSeq 2 k lam' = rowColorSeq 2 k lam := by
          rw [hshift, cyclicShiftLeft_self]
        have hsign_eq : rSign 2 lam = rSign 2 lam' := by
          rw [rSign_def, hrSign_k]
          change rSignK 2 k lam = rSignK 2 k lam'
          rw [rSignK_def, rSignK_def, rInvNum_def, rInvNum_def, rInvNum_def, hseq_eq]
        rw [hodd, hsign_eq]
        exact ⟨hev', hsign'⟩
      · have ha1 : a + 1 < k := hrim.lt_colLen_of_rimHookRows_eq_Icc hrows
        let u := rowColorSeq 2 k lam
        have hu_len : u.length = k := length_rowColorSeq 2 k lam
        have hshift_swap : cyclicShiftLeft u a (a + 1) = (u.set a u[a + 1]).set (a + 1) u[a] := by
          refine List.ext_getElem (by simp [u]) fun i hi₁ hi₂ ↦ ?_
          simp only [cyclicShiftLeft_def, List.getElem_ofFn]
          rcases eq_or_ne i a with hi_eq | hia
          · subst hi_eq
            simp [List.getD_eq_getElem?_getD, getElem?_pos u (i + 1) (by omega),
              List.getElem_set_ne (by omega : i + 1 ≠ i)]
          · rcases eq_or_ne i (a + 1) with hi1_eq | hia1
            · subst hi1_eq
              simp [List.getD_eq_getElem?_getD, getElem?_pos u a (by omega)]
            · simp [hia1, show ¬ (a ≤ i ∧ i ≤ a) by omega,
                List.getElem_set_ne (Ne.symm hia1), List.getElem_set_ne (Ne.symm hia)]
        by_cases heq_u : u[a]'(by omega) = u[a + 1]'(by omega)
        · have hodd :=
            hsame (by rw [length_rowColorSeq]; omega) (by rw [length_rowColorSeq]; omega) heq_u
          have hseq_eq : rowColorSeq 2 k lam' = rowColorSeq 2 k lam := by
            rw [hshift]
            change cyclicShiftLeft u a (a + 1) = u
            rw [hshift_swap, ← heq_u, List.set_getElem_self, heq_u, List.set_getElem_self]
          have hsign_eq : rSign 2 lam = rSign 2 lam' := by
            rw [rSign_def, hrSign_k]
            change rSignK 2 k lam = rSignK 2 k lam'
            rw [rSignK_def, rSignK_def, rInvNum_def, rInvNum_def, rInvNum_def, hseq_eq]
          rw [hodd, hsign_eq]
          exact ⟨hev', hsign'⟩
        · have hadj : IsDistinctAdjSwap (rowColorSeq 2 k lam) (rowColorSeq 2 k lam') := by
            refine ⟨a, by rw [length_rowColorSeq]; exact ha1, heq_u, ?_⟩
            rw [hshift]; exact hshift_swap
          have hsign_neg : rSign 2 lam = - rSign 2 lam' := by
            rw [rSign_def, hrSign_k]
            change rSignK 2 k lam = - rSignK 2 k lam'
            have hpar := not_even_listInvCount_add_of_isDistinctAdjSwap hadj
            rw [rSignK_def, rSignK_def, rInvNum_def, rInvNum_def, rInvNum_def]
            split_ifs with hev1 hev2 hev2
            · exfalso
              obtain ⟨x, hx⟩ := hev1; obtain ⟨y, hy⟩ := hev2
              exact hpar ⟨x + y - listInvCount (rowColorSeq 2 k ⊥), by omega⟩
            · norm_num
            · norm_num
            · exfalso
              rcases Nat.even_or_odd (listInvCount (rowColorSeq 2 k lam) +
                listInvCount (rowColorSeq 2 k ⊥)) with h1 | ⟨x, hx⟩
              · exact hev1 h1
              · rcases Nat.even_or_odd (listInvCount (rowColorSeq 2 k lam') +
                  listInvCount (rowColorSeq 2 k ⊥)) with h2 | ⟨y, hy⟩
                · exact hev2 h2
                · exact hpar ⟨x + y + 1 - listInvCount (rowColorSeq 2 k ⊥), by omega⟩
          rcases hdiff (by rw [length_rowColorSeq]; omega) (by rw [length_rowColorSeq]; omega)
            heq_u with hplus | hminus
          · obtain ⟨m, hm⟩ := hev'
            refine ⟨⟨m + 1, by omega⟩, ?_⟩
            have hdiv : oddPartsCount lam / 2 = oddPartsCount lam' / 2 + 1 := by
              generalize oddPartsCount lam = x, oddPartsCount lam' = y at hplus ⊢; omega
            rw [hsign_neg, hsign', hdiv, pow_succ]; ring
          · obtain ⟨m, hm⟩ := hev'
            refine ⟨⟨m - 1, by omega⟩, ?_⟩
            have hdiv : oddPartsCount lam' / 2 = oddPartsCount lam / 2 + 1 := by
              generalize oddPartsCount lam = x, oddPartsCount lam' = y at hminus ⊢; omega
            rw [hsign_neg, hsign', hdiv, pow_succ]; ring

/-- **Lübeck–Prasad–Ayyer $r = 2$ odd-parts formula**: for every Young diagram `lam` with empty
$2$-core, the number of odd parts $\mathrm{odd}(\lambda)$ is even and
$\mathrm{sign}_2(\lambda) = (-1)^{\mathrm{odd}(\lambda) / 2}$. -/
theorem even_oddPartsCount_and_rSign_two_of_hasEmptyCore {lam : YoungDiagram}
    (hcore : HasEmptyCore 2 lam) :
    Even (oddPartsCount lam) ∧ rSign 2 lam = (-1 : ℤ) ^ (oddPartsCount lam / 2) :=
  even_oddPartsCount_and_rSign_two_aux lam.card lam rfl hcore

/-- Every Young diagram `lam` with empty $2$-core has an even number of odd parts. -/
theorem even_oddPartsCount_of_hasEmptyCore_two {lam : YoungDiagram} (hcore : HasEmptyCore 2 lam) :
    Even (oddPartsCount lam) :=
  (even_oddPartsCount_and_rSign_two_of_hasEmptyCore hcore).1

/-- For every Young diagram `lam` with empty $2$-core,
$\mathrm{sign}_2(\lambda) = (-1)^{\mathrm{odd}(\lambda) / 2}$. -/
theorem rSign_two_eq_neg_one_pow_oddPartsCount_div_two {lam : YoungDiagram}
    (hcore : HasEmptyCore 2 lam) :
    rSign 2 lam = (-1 : ℤ) ^ (oddPartsCount lam / 2) :=
  (even_oddPartsCount_and_rSign_two_of_hasEmptyCore hcore).2

end Papers.arxiv_2107_11899

end
