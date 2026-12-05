module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Kuroda, Tran Giang Nam, "Anick type
   automorphisms and new irreducible representations of Leavitt path algebras",
   arXiv:2103.00698v1, https://arxiv.org/abs/2103.00698v1, DOI: https://doi.org/10.4171/jncg/489.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00698.TwistedSimpleModules

/-!
# Classification of Simple Modules and Examples (`arXiv:2103.00698`)

Formalizes Examples 3.7 (`main.tex` lines 557–562), the equivalence relation $\equiv_{f, c}$ on
$A_{R_n}(e_1, e_2)$ (`main.tex` lines 564–565; note the minor typo `$A_{R_n}(e_1, e_n)$` at lines
564–565 vs `$A_{R_n}(e_1, e_2)$` at line 572), and Theorem 3.8 (`\label{Irrrep2}`, `main.tex`
lines 569–582) giving a disjoint family of pairwise non-isomorphic simple left $L_K(R_n)$-modules
combining irrational Chen modules, simple closed modules, and Anick-twisted simple modules.

## Main declarations

* `Papers.«arxiv-2103.00698».isSpecialClosedPath_weightedRoseTwo_iff`,
  `Papers.«arxiv-2103.00698».mem_anickRoseSubalgebra_two_iff`,
  `Papers.«arxiv-2103.00698».polyPetalOne_ne_mul_one_sub_specialClosed`,
  `Papers.«arxiv-2103.00698».nonempty_twistedSimpleClosedModule_polyPetalOne_linearEquiv_iff`,
  `Papers.«arxiv-2103.00698».nonempty_twistedSimpleClosedModule_petalOne_equiv_mul_ghost_petalTwo`:
  Examples 3.7 over $R_n$ and $R_2$.
* `Papers.«arxiv-2103.00698».anickModSetoid`,
  `Papers.«arxiv-2103.00698».irrationalTailSetoid`,
  `Papers.«arxiv-2103.00698».RoseSimpleFamilyIndex`,
  `Papers.«arxiv-2103.00698».roseSimpleModule`,
  `Papers.«arxiv-2103.00698».isSimpleModule_roseSimpleModule`,
  `Papers.«arxiv-2103.00698».nonempty_roseSimpleModule_linearEquiv_iff`:
  Theorem 3.8 (`\label{Irrrep2}`).
-/

public section

universe u v w

namespace Papers.arxiv_2103_00698

open Quiver Quiver.RowFiniteLeavittPathAlgebra Polynomial

/-! ### 1. Examples 3.7: $C_s(R_2)$, $A_{R_2}(e_1, e_2)$, $K[e_1]$, and an isomorphism witness -/

section Examples37

private theorem weightedRoseTwo_hom_eq_petalOne_or_petalTwo
    (e : (@WeightedRoseQuiver.base 2) ⟶ WeightedRoseQuiver.base) :
    e = petalOne (le_refl 2) ∨ e = petalTwo (le_refl 2) := by
  classical
  let _ : Fintype (Quiver.Star (@WeightedRoseQuiver.base 2)) :=
    Fintype.ofEquiv (Fin 2) (weightedRoseStarEquivFin 2).symm
  have hcard : Fintype.card (Quiver.Star (@WeightedRoseQuiver.base 2)) = 2 :=
    (Fintype.card_congr (weightedRoseStarEquivFin 2)).trans (Fintype.card_fin 2)
  let x₁ : Quiver.Star (@WeightedRoseQuiver.base 2) :=
    ⟨WeightedRoseQuiver.base, petalOne (le_refl 2)⟩
  let x₂ : Quiver.Star (@WeightedRoseQuiver.base 2) :=
    ⟨WeightedRoseQuiver.base, petalTwo (le_refl 2)⟩
  have hxne : x₁ ≠ x₂ := fun h ↦ petalOne_ne_petalTwo (le_refl 2) (Sigma.mk.inj h).2.eq
  have huniv : ({x₁, x₂} : Finset (Quiver.Star (@WeightedRoseQuiver.base 2))) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hxne, hcard])
  have hmem : (⟨WeightedRoseQuiver.base, e⟩ : Quiver.Star (@WeightedRoseQuiver.base 2)) ∈
      ({x₁, x₂} : Finset _) :=
    huniv ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with h | h
  · exact Or.inl (Sigma.mk.inj h).2.eq
  · rw [Finset.mem_singleton] at h
    exact Or.inr (Sigma.mk.inj h).2.eq

private theorem toTotalList_not_mem_petalTwo_iff {n : ℕ} (hn : 2 ≤ n)
    (stem : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base) :
    (∀ (i : ℕ) (hi : i < stem.length), stem.arrowAt hi ≠ petalTwo hn) ↔
      (⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo hn⟩ :
          Quiver.Total (WeightedRoseQuiver n)) ∉ stem.toTotalList := by
  refine ⟨fun hstem hmem ↦ ?_, fun hnot i hi heq ↦ hnot ?_⟩
  · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hil : i < stem.length := by simpa [Path.length_toTotalList] using hi
    rw [Path.toTotalList_getElem_eq stem hil] at hget
    obtain ⟨hv0, hv1, har⟩ := Quiver.Total.ext_iff.mp hget
    cases hv0; cases hv1
    exact hstem i hil har.eq
  · have hget := Path.toTotalList_getElem_eq stem hi
    have hv0 : stem.vertexAt i = WeightedRoseQuiver.base := Subsingleton.elim _ _
    have hv1 : stem.vertexAt (i + 1) = WeightedRoseQuiver.base := Subsingleton.elim _ _
    have hmem : stem.toTotalList[i]'(by simpa [Path.length_toTotalList] using hi) ∈
        stem.toTotalList := List.getElem_mem _
    rw [hget] at hmem
    simpa [hv0, hv1, heq] using hmem

private theorem mem_toTotalList_petalOne_loopPow {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    {t : Quiver.Total (WeightedRoseQuiver n)}
    (ht : t ∈ ((petalOne hn).toPath.loopPow m).toTotalList) :
    t = ⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalOne hn⟩ := by
  induction m with
  | zero => simp at ht
  | succ m ih =>
    rw [Path.loopPow_succ', Path.toTotalList_comp, List.mem_append,
      Path.toTotalList_toPath, List.mem_singleton] at ht
    rcases ht with ht | ht
    · exact ht
    · exact ih ht

private theorem petalTwo_mem_toTotalList_loopPow_succ {n : ℕ} {hn : 2 ≤ n}
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) (m : ℕ) :
    (⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo hn⟩ :
        Quiver.Total (WeightedRoseQuiver n)) ∈ (c.loopPow (m + 1)).toTotalList := by
  obtain ⟨stem, _, rfl⟩ := isSpecialClosedPath_iff.mp hc
  rw [Path.loopPow_succ, Path.comp_cons, Path.toTotalList_cons, List.mem_append,
    List.mem_singleton]
  exact Or.inr rfl

/-- **Examples 3.7(1)** (`main.tex` line 559): the special closed paths of $R_2$ are precisely the
paths $e_1^m e_2$ ($m \in \mathbb{N}$, with $m = 0$ giving $e_2$). -/
theorem isSpecialClosedPath_weightedRoseTwo_iff
    {c : Path (@WeightedRoseQuiver.base 2) WeightedRoseQuiver.base} :
    IsSpecialClosedPath (le_refl 2) c ↔
      ∃ m : ℕ, c = ((petalOne (le_refl 2)).toPath.loopPow m).cons (petalTwo (le_refl 2)) := by
  constructor
  · intro hc
    obtain ⟨stem, hstem, rfl⟩ := isSpecialClosedPath_iff.mp hc
    have hnot := (toTotalList_not_mem_petalTwo_iff (le_refl 2) stem).mp hstem
    have hind : ∀ {w : WeightedRoseQuiver 2} (s : Path (@WeightedRoseQuiver.base 2) w),
        (⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo (le_refl 2)⟩ :
            Quiver.Total (WeightedRoseQuiver 2)) ∉ s.toTotalList →
          ∃ m : ℕ, s.cast rfl (Subsingleton.elim w WeightedRoseQuiver.base) =
            (petalOne (le_refl 2)).toPath.loopPow m := by
      intro w s
      induction s with
      | nil =>
        intro _
        exact ⟨0, by rw [Path.loopPow_zero]; rfl⟩
      | @cons b w' s' e ih =>
        intro hnot'
        cases b
        cases w'
        rw [Path.toTotalList_cons, List.mem_append, List.mem_singleton, not_or] at hnot'
        obtain ⟨m, hm⟩ := ih hnot'.1
        have hm' : s' = (petalOne (le_refl 2)).toPath.loopPow m := by
          simpa [Path.cast_rfl_rfl] using hm
        rcases weightedRoseTwo_hom_eq_petalOne_or_petalTwo e with rfl | rfl
        · refine ⟨m + 1, ?_⟩
          change s'.cons (petalOne (le_refl 2)) = (petalOne (le_refl 2)).toPath.loopPow (m + 1)
          rw [hm', Path.loopPow_succ]
          rfl
        · exact absurd rfl hnot'.2
    obtain ⟨m, hm⟩ := hind stem hnot
    have hm' : stem = (petalOne (le_refl 2)).toPath.loopPow m := by
      simpa [Path.cast_rfl_rfl] using hm
    exact ⟨m, by rw [hm']⟩
  · rintro ⟨m, rfl⟩
    refine isSpecialClosedPath_iff.mpr ⟨(petalOne (le_refl 2)).toPath.loopPow m, ?_, rfl⟩
    rw [toTotalList_not_mem_petalTwo_iff]
    intro hmem
    exact (petalOne_ne_petalTwo (le_refl 2)).symm
      (Quiver.Total.ext_iff.mp (mem_toTotalList_petalOne_loopPow (le_refl 2) m hmem)).2.2.eq

/-- **Examples 3.7(1)** (explicit $\{e_2\} \cup \{e_1^m e_2 \mid m \ge 1\}$ phrasing matching
`main.tex` line 559). -/
theorem isSpecialClosedPath_weightedRoseTwo_iff_cases
    {c : Path (@WeightedRoseQuiver.base 2) WeightedRoseQuiver.base} :
    IsSpecialClosedPath (le_refl 2) c ↔
      c = (petalTwo (le_refl 2)).toPath ∨
        ∃ m : ℕ, 1 ≤ m ∧
          c = ((petalOne (le_refl 2)).toPath.loopPow m).cons (petalTwo (le_refl 2)) := by
  rw [isSpecialClosedPath_weightedRoseTwo_iff]
  constructor
  · rintro ⟨_ | m, rfl⟩
    · exact Or.inl (by rw [Path.loopPow_zero]; rfl)
    · exact Or.inr ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), rfl⟩
  · rintro (rfl | ⟨m, _, rfl⟩)
    · exact ⟨0, by rw [Path.loopPow_zero]; rfl⟩
    · exact ⟨m, rfl⟩

/-- **Examples 3.7(2)** (`main.tex` lines 559–560): over $R_2$, the Anick subalgebra
$A_{R_2}(e_1, e_2)$ equals the $K$-linear span of monomials
$\{e_1^m (e_2^*)^l \mid m, l \ge 0\}$. -/
theorem mem_anickRoseSubalgebra_two_iff (K : Type w) [CommRing K]
    {x : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 2)} :
    x ∈ anickRoseSubalgebra K (le_refl 2) ↔
      x ∈ Submodule.span K
        {y : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 2) |
          ∃ m l : ℕ,
            y = arrow (k := K) (petalOne (le_refl 2)) ^ m *
              ghost (k := K) (petalTwo (le_refl 2)) ^ l} := by
  let S₀ : Submodule K (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 2)) :=
    Submodule.span K
      {y : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 2) |
        ∃ m l : ℕ,
          y = arrow (k := K) (petalOne (le_refl 2)) ^ m *
            ghost (k := K) (petalTwo (le_refl 2)) ^ l}
  have hS₀_one : (1 : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 2)) ∈ S₀ :=
    Submodule.subset_span ⟨0, 0, by simp⟩
  have hmul_gen : ∀ m₁ l₁ m₂ l₂ : ℕ,
      (arrow (k := K) (petalOne (le_refl 2)) ^ m₁ *
          ghost (k := K) (petalTwo (le_refl 2)) ^ l₁) *
        (arrow (k := K) (petalOne (le_refl 2)) ^ m₂ *
          ghost (k := K) (petalTwo (le_refl 2)) ^ l₂) ∈ S₀ := by
    intro m₁ l₁ m₂ l₂
    rcases Nat.eq_zero_or_pos l₁ with rfl | hl₁
    · rw [pow_zero, mul_one, ← mul_assoc, ← pow_add]
      exact Submodule.subset_span ⟨m₁ + m₂, l₂, rfl⟩
    · rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
      · rw [pow_zero, one_mul, mul_assoc, ← pow_add]
        exact Submodule.subset_span ⟨m₁, l₁ + l₂, rfl⟩
      · obtain ⟨l₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl₁.ne'
        obtain ⟨m₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₂.ne'
        have hzero : ghost (k := K) (petalTwo (le_refl 2)) *
            arrow (k := K) (petalOne (le_refl 2)) = 0 :=
          ghost_mul_arrow_of_ne
            (x := ⟨WeightedRoseQuiver.base, petalTwo (le_refl 2)⟩)
            (y := ⟨WeightedRoseQuiver.base, petalOne (le_refl 2)⟩)
            fun h ↦ petalOne_ne_petalTwo (le_refl 2) (Sigma.mk.inj h).2.eq.symm
        have hprod :
            (arrow (k := K) (petalOne (le_refl 2)) ^ m₁ *
                ghost (k := K) (petalTwo (le_refl 2)) ^ (l₁' + 1)) *
              (arrow (k := K) (petalOne (le_refl 2)) ^ (m₂' + 1) *
                ghost (k := K) (petalTwo (le_refl 2)) ^ l₂) = 0 := by
          rw [pow_succ, pow_succ']
          calc (arrow (petalOne (le_refl 2)) ^ m₁ *
                  (ghost (petalTwo (le_refl 2)) ^ l₁' * ghost (petalTwo (le_refl 2)))) *
                ((arrow (petalOne (le_refl 2)) * arrow (petalOne (le_refl 2)) ^ m₂') *
                  ghost (petalTwo (le_refl 2)) ^ l₂)
              = (arrow (petalOne (le_refl 2)) ^ m₁ * ghost (petalTwo (le_refl 2)) ^ l₁') *
                  ((ghost (petalTwo (le_refl 2)) * arrow (petalOne (le_refl 2))) *
                    (arrow (petalOne (le_refl 2)) ^ m₂' *
                      ghost (petalTwo (le_refl 2)) ^ l₂)) := by
                  simp only [mul_assoc]
            _ = 0 := by rw [hzero, zero_mul, mul_zero]
        rw [hprod]
        exact S₀.zero_mem
  have hS₀_mul : ∀ {a b : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 2)},
      a ∈ S₀ → b ∈ S₀ → a * b ∈ S₀ := fun {a b} ha hb ↦ by
    refine Submodule.span_induction (fun _ ⟨m₁, l₁, hx⟩ ↦ ?_) (by rw [zero_mul]; exact S₀.zero_mem)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact S₀.add_mem h₁ h₂)
      (fun c _ _ h ↦ by rw [smul_mul_assoc]; exact S₀.smul_mem c h) ha
    subst hx
    refine Submodule.span_induction (fun _ ⟨m₂, l₂, hy⟩ ↦ ?_) (by rw [mul_zero]; exact S₀.zero_mem)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact S₀.add_mem h₁ h₂)
      (fun c _ _ h ↦ by rw [mul_smul_comm]; exact S₀.smul_mem c h) hb
    subst hy
    exact hmul_gen m₁ l₁ m₂ l₂
  let S : Subalgebra K (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver 2)) :=
    { carrier := ↑S₀
      zero_mem' := S₀.zero_mem
      add_mem' := S₀.add_mem
      one_mem' := hS₀_one
      mul_mem' := fun ha hb ↦ hS₀_mul ha hb
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S₀.smul_mem c hS₀_one }
  constructor
  · intro hx
    have hle : anickRoseSubalgebra K (le_refl 2) ≤ S := by
      rw [anickSubalgebra_le_iff]
      refine ⟨fun u ↦ ?_, fun a b e he ↦ ?_, fun a b e he ↦ ?_⟩
      · cases u
        rw [vertex_weightedRose_base_eq_one]
        exact hS₀_one
      · cases a; cases b
        rcases weightedRoseTwo_hom_eq_petalOne_or_petalTwo e with rfl | rfl
        · exact Submodule.subset_span ⟨1, 0, by rw [pow_one, pow_zero, mul_one]⟩
        · exact absurd rfl he
      · cases a; cases b
        rcases weightedRoseTwo_hom_eq_petalOne_or_petalTwo e with rfl | rfl
        · exact absurd rfl he
        · exact Submodule.subset_span ⟨0, 1, by rw [pow_zero, pow_one, one_mul]⟩
    exact hle hx
  · intro hx
    refine Submodule.span_induction (fun _ ⟨m, l, hy⟩ ↦ ?_)
      (Subalgebra.zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ Subalgebra.add_mem _ h₁ h₂)
      (fun c _ _ h ↦ Subalgebra.smul_mem _ h c) hx
    subst hy
    exact Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (arrow_first_mem_anickSubalgebra (petalOne_ne_petalTwo (le_refl 2))) m)
      (Subalgebra.pow_mem _ (ghost_second_mem_anickSubalgebra (petalOne_ne_petalTwo (le_refl 2))) l)

/-- Every polynomial $P(e_1) \in K[e_1]$ belongs to $A_{R_n}(e_1, e_2)$ (`main.tex` line 560). -/
theorem aeval_petalOne_mem_anickRoseSubalgebra (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (P : Polynomial K) :
    Polynomial.aeval (arrow (k := K) (petalOne hn)) P ∈ anickRoseSubalgebra K hn := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | monomial m c =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (arrow_first_mem_anickSubalgebra (petalOne_ne_petalTwo hn)) m) c

/-- Bundled element $P(e_1) \in A_{R_n}(e_1, e_2)$ associated to `P : Polynomial K`. -/
noncomputable def polyPetalOneElement (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (P : Polynomial K) : anickRoseSubalgebra K hn :=
  ⟨Polynomial.aeval (arrow (k := K) (petalOne hn)) P,
    aeval_petalOne_mem_anickRoseSubalgebra K hn P⟩

@[simp]
theorem coe_polyPetalOneElement (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (P : Polynomial K) :
    (polyPetalOneElement K hn P).1 = Polynomial.aeval (arrow (k := K) (petalOne hn)) P := by
  rfl

private theorem arrow_petalOne_pow_eq_realPath {K : Type w} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (m : ℕ) :
    arrow (k := K) (petalOne hn) ^ m = realPath (k := K) ((petalOne hn).toPath.loopPow m) := by
  induction m with
  | zero => simp [Path.loopPow_zero, realPath_nil]
  | succ m ih =>
    rw [pow_succ', ih, Path.loopPow_succ', realPath_comp, realPath_toPath]

/-- **Examples 3.7(3)** (`main.tex` line 560): for any $c \in C_s(R_n)$, nonzero $P \in K[X]$, and
$r \in L_K(R_n)$, $P(e_1) \neq r (1 - c)$ in $L_K(R_n)$. -/
theorem polyPetalOne_ne_mul_one_sub_specialClosed {K : Type w} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) {P : Polynomial K} (hP : P ≠ 0)
    (r : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)) :
    Polynomial.aeval (arrow (k := K) (petalOne hn)) P ≠
      r * evalClosedPathVal K c (1 - Polynomial.X) := by
  classical
  let α : InfinitePath (WeightedRoseQuiver n) :=
    c.periodicInfinitePath hc.isPrimitiveClosed.length_pos
  have hv0 : WeightedRoseQuiver.base = α.head :=
    (Path.periodicInfinitePath_vertex_zero c hc.isPrimitiveClosed.length_pos).symm
  have h1c_gen : evalClosedPathVal K c (1 - Polynomial.X) • chenGen K α = 0 := by
    rw [evalClosedPathVal_sub, evalClosedPathVal_one, evalClosedPathVal_X,
      vertex_weightedRose_base_eq_one, sub_smul, one_smul]
    have hc_gen : realPath (k := K) c • chenGen K α = chenGen K α := by
      rw [chenGen_def, realPath_smul_chenBasisElem, dite_eq_left hv0]
      exact (chenBasisElem_eq_iff (K := K) _ _).mpr
        (Path.prependPath_periodicInfinitePath c hc.isPrimitiveClosed.length_pos)
    rw [hc_gen, sub_self]
  let φ : ℕ → {q // α.TailEquiv q} := fun m ↦
    ⟨prependPeriodicRay c hc.isPrimitiveClosed.length_pos
        ⟨WeightedRoseQuiver.base, (petalOne hn).toPath.loopPow m⟩,
      by
        rw [prependPeriodicRay_def]
        exact (α.tailEquiv_prependPath _).symm⟩
  have hφ_inj : Function.Injective φ := fun m₁ m₂ hm ↦ by
    have hpre : prependPeriodicRay c hc.isPrimitiveClosed.length_pos
        ⟨WeightedRoseQuiver.base, (petalOne hn).toPath.loopPow m₁⟩ =
        prependPeriodicRay c hc.isPrimitiveClosed.length_pos
          ⟨WeightedRoseQuiver.base, (petalOne hn).toPath.loopPow m₂⟩ :=
      congrArg Subtype.val hm
    obtain ⟨_, hcase⟩ := (prependPeriodicRay_eq_iff hc.isPrimitiveClosed).mp hpre
    have hlen_eq : ∀ {m a b : ℕ}
        (h : (petalOne hn).toPath.loopPow a = ((petalOne hn).toPath.loopPow b).comp (c.loopPow m)),
        a = b := by
      intro m a b h
      have hm0 : m = 0 := by
        cases m with
        | zero => rfl
        | succ m' =>
          exfalso
          have hmem : (⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo hn⟩ :
              Quiver.Total (WeightedRoseQuiver n)) ∈
                ((petalOne hn).toPath.loopPow a).toTotalList := by
            rw [h, Path.toTotalList_comp, List.mem_append]
            exact Or.inr (petalTwo_mem_toTotalList_loopPow_succ hc m')
          exact (petalOne_ne_petalTwo hn).symm
            (Quiver.Total.ext_iff.mp (mem_toTotalList_petalOne_loopPow hn a hmem)).2.2.eq
      subst hm0
      rw [Path.loopPow_zero, Path.comp_nil] at h
      have hlen := congrArg Path.length h
      simp only [Path.length_loopPow, Path.length_toPath, mul_one] at hlen
      exact hlen
    rcases hcase with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact (hlen_eq (by simpa using hk)).symm
    · exact hlen_eq (by simpa using hk)
  intro heq
  have hsmul : (Polynomial.aeval (arrow (k := K) (petalOne hn)) P) • chenGen K α = 0 := by
    rw [heq, mul_smul, h1c_gen, smul_zero]
  have hchen_eq : ∀ {q₁ q₂ : InfinitePath (WeightedRoseQuiver n)}
      {h₁ : α.TailEquiv q₁} {h₂ : α.TailEquiv q₂},
      q₁ = q₂ → chenBasisElem K α q₁ h₁ = chenBasisElem K α q₂ h₂ := fun {_ _} _ _ hq ↦ by
    subst hq; rfl
  have hP_smul : (Polynomial.aeval (arrow (k := K) (petalOne hn)) P) • chenGen K α =
      ∑ m ∈ P.support, P.coeff m • chenBasisElem K α (φ m).1 (φ m).2 := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc,
      arrow_petalOne_pow_eq_realPath, chenGen_def, realPath_smul_chenBasisElem, dite_eq_left hv0]
    refine congrArg (P.coeff m • ·) (hchen_eq ?_)
    rw [show (φ m).1 = prependPeriodicRay c hc.isPrimitiveClosed.length_pos
      ⟨WeightedRoseQuiver.base, (petalOne hn).toPath.loopPow m⟩ from rfl, prependPeriodicRay_def]
  rw [hP_smul] at hsmul
  obtain ⟨m₀, hm₀⟩ := Polynomial.support_nonempty.mpr hP
  let B := chenModuleBasis K α
  have hcoord := congrArg (fun v ↦ B.coord (φ m₀) v) hsmul
  rw [map_zero, map_sum] at hcoord
  have hsum_single : (∑ m ∈ P.support,
      B.coord (φ m₀) (P.coeff m • chenBasisElem K α (φ m).1 (φ m).2)) = P.coeff m₀ := by
    rw [Finset.sum_eq_single m₀]
    · rw [map_smul, ← chenModuleBasis_apply K α (φ m₀), B.coord_apply, B.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro m _ hmm₀
      rw [map_smul, ← chenModuleBasis_apply K α (φ m), B.coord_apply, B.repr_self,
        Finsupp.single_eq_of_ne (fun h ↦ hmm₀ (hφ_inj h).symm), smul_eq_mul, mul_zero]
    · intro hm₀'
      exact absurd hm₀ hm₀'
  rw [hsum_single] at hcoord
  exact (Polynomial.mem_support_iff.mp hm₀) hcoord

/-- Injectivity of the polynomial embedding $K[X] \hookrightarrow L_K(R_n)$ sending $X \mapsto e_1$
(`main.tex` line 560: $K[e_1] \subset A_{R_2}(e_1, e_2)$). -/
theorem aeval_petalOne_injective (K : Type w) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (Polynomial.aeval (arrow (k := K) (petalOne hn)) :
      Polynomial K →ₐ[K] RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)) := by
  intro P Q hPQ
  by_contra hne
  have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hc : IsSpecialClosedPath hn (petalTwo hn).toPath :=
    isSpecialClosedPath_iff.mpr ⟨Path.nil, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), rfl⟩
  have h0 := polyPetalOne_ne_mul_one_sub_specialClosed hn hc hdiff 0
  rw [map_sub, hPQ, sub_self, zero_mul] at h0
  exact h0 rfl

/-- **Examples 3.7(4)** (`main.tex` lines 559–560): the family
$\{S^{1 - x, P(e_1)}_c \mid c \in C_s(R_n), P \in K[x]\}$ consists of pairwise non-isomorphic
simple left $L_K(R_n)$-modules. -/
theorem nonempty_twistedSimpleClosedModule_polyPetalOne_linearEquiv_iff
    {K : Type w} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {c d : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) (hd : IsSpecialClosedPath hn d)
    (P Q : Polynomial K) :
    Nonempty (TwistedSimpleClosedModule K hn c (1 - Polynomial.X) (polyPetalOneElement K hn P)
      ≃ₗ[RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
        TwistedSimpleClosedModule K hn d (1 - Polynomial.X) (polyPetalOneElement K hn Q)) ↔
      c = d ∧ P = Q := by
  rw [nonempty_twistedSimpleClosedModule_linearEquiv_iff hc hd
      isConstOneIrreducible_one_sub_X isConstOneIrreducible_one_sub_X]
  refine ⟨fun ⟨_, hcd, r, hr⟩ ↦ ⟨hcd, ?_⟩, fun ⟨hcd, hPQ⟩ ↦ ⟨rfl, hcd, 0, ?_⟩⟩
  · by_contra hne
    have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hne' := polyPetalOne_ne_mul_one_sub_specialClosed hn hc hdiff r
    rw [map_sub] at hne'
    exact hne' hr
  · subst hPQ
    simp

/-- `e₁ * e₂^* ∈ A_{R_n}(e_1, e_2)`. -/
theorem petalOne_mul_ghost_petalTwo_mem_anickRoseSubalgebra (K : Type w) [CommRing K]
    {n : ℕ} (hn : 2 ≤ n) :
    arrow (k := K) (petalOne hn) * ghost (k := K) (petalTwo hn) ∈ anickRoseSubalgebra K hn :=
  Subalgebra.mul_mem _ (arrow_first_mem_anickSubalgebra (petalOne_ne_petalTwo hn))
    (ghost_second_mem_anickSubalgebra (petalOne_ne_petalTwo hn))

/-- **Examples 3.7(5)** (`main.tex` lines 561–562): $e_1 e_2^* - e_1 = (e_1 e_2^*)(1 - e_2)$. -/
theorem petalOne_mul_ghost_petalTwo_sub_petalOne (K : Type w) [CommRing K]
    {n : ℕ} (hn : 2 ≤ n) :
    arrow (k := K) (petalOne hn) * ghost (k := K) (petalTwo hn) -
        arrow (k := K) (petalOne hn) =
      (arrow (k := K) (petalOne hn) * ghost (k := K) (petalTwo hn)) *
        evalClosedPathVal K (petalTwo hn).toPath (1 - Polynomial.X) := by
  rw [evalClosedPathVal_sub, evalClosedPathVal_one, evalClosedPathVal_X,
    vertex_weightedRose_base_eq_one, realPath_toPath, mul_sub, mul_one, mul_assoc,
    ghost_mul_arrow_self, vertex_weightedRose_base_eq_one, mul_one]

/-- Distinctness of the Anick parameters $e_1 \neq e_1 e_2^*$ in $L_K(R_n)$. -/
theorem petalOne_ne_mul_ghost_petalTwo (K : Type w) [CommRing K] [Nontrivial K]
    {n : ℕ} (hn : 2 ≤ n) :
    arrow (k := K) (petalOne hn) ≠
      arrow (k := K) (petalOne hn) * ghost (k := K) (petalTwo hn) := by
  classical
  intro heq
  let α : InfinitePath (WeightedRoseQuiver n) :=
    (petalOne hn).toPath.periodicInfinitePath (by simp)
  have hv0 : WeightedRoseQuiver.base = α.head :=
    (Path.periodicInfinitePath_vertex_zero (petalOne hn).toPath (by simp)).symm
  have h1 : arrow (k := K) (petalOne hn) • chenGen K α = chenGen K α := by
    rw [← realPath_toPath, chenGen_def, realPath_smul_chenBasisElem, dite_eq_left hv0]
    exact (chenBasisElem_eq_iff (K := K) _ _).mpr
      (Path.prependPath_periodicInfinitePath (petalOne hn).toPath (by simp))
  have h2 : (arrow (k := K) (petalOne hn) * ghost (k := K) (petalTwo hn)) • chenGen K α = 0 := by
    rw [mul_smul, chenGen_def, ghost_smul_chenBasisElem]
    have hneq : (⟨α.vertex 0, α.vertex 1, α.arrow 0⟩ : Quiver.Total (WeightedRoseQuiver n)) ≠
        ⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo hn⟩ := by
      have ha0 : α.arrow 0 = petalOne hn := by
        have hper := congrArg (·[0]?)
          (Path.toTotalList_prefixPath_periodicInfinitePath (petalOne hn).toPath (by simp))
        rw [Path.length_toPath] at hper
        have htot := InfinitePath.toTotalList_prefixPath_getElem α 1 (i := 0) (by simp)
        have h0 : (α.prefixPath 1).toTotalList[0]? =
            some (⟨α.vertex 0, α.vertex 1, α.arrow 0⟩ : Quiver.Total (WeightedRoseQuiver n)) := by
          rw [List.getElem?_eq_getElem
            (by rw [Path.length_toTotalList, α.length_prefixPath]; exact Nat.zero_lt_one), htot]
        have h1' : (petalOne hn).toPath.toTotalList[0]? =
            some (⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalOne hn⟩ :
              Quiver.Total (WeightedRoseQuiver n)) := by
          simp
        rw [h0, h1'] at hper
        exact (Quiver.Total.ext_iff.mp (Option.some.inj hper)).2.2.eq
      intro ht
      exact (petalOne_ne_petalTwo hn) (ha0 ▸ (Quiver.Total.ext_iff.mp ht).2.2.eq)
    rw [ite_eq_right hneq, smul_zero]
  rw [heq, h2] at h1
  exact chenGen_ne_zero K α h1.symm

/-- **Examples 3.7(5)** (`main.tex` lines 561–562): for $p = e_1$ and $q = e_1 e_2^*$,
$S^{1 - x, e_1}_{e_2} \cong S^{1 - x, e_1 e_2^*}_{e_2}$ as left $L_K(R_n)$-modules. -/
theorem nonempty_twistedSimpleClosedModule_petalOne_equiv_mul_ghost_petalTwo
    (K : Type w) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (TwistedSimpleClosedModule K hn (petalTwo hn).toPath (1 - Polynomial.X)
        ⟨arrow (k := K) (petalOne hn), arrow_first_mem_anickSubalgebra (petalOne_ne_petalTwo hn)⟩
      ≃ₗ[RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
        TwistedSimpleClosedModule K hn (petalTwo hn).toPath (1 - Polynomial.X)
          ⟨arrow (k := K) (petalOne hn) * ghost (k := K) (petalTwo hn),
            petalOne_mul_ghost_petalTwo_mem_anickRoseSubalgebra K hn⟩) := by
  have hc : IsSpecialClosedPath hn (petalTwo hn).toPath :=
    isSpecialClosedPath_iff.mpr ⟨Path.nil, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), rfl⟩
  rw [nonempty_twistedSimpleClosedModule_linearEquiv_iff hc hc
      isConstOneIrreducible_one_sub_X isConstOneIrreducible_one_sub_X]
  refine ⟨rfl, rfl, -(arrow (k := K) (petalOne hn) * ghost (k := K) (petalTwo hn)), ?_⟩
  rw [neg_mul, ← petalOne_mul_ghost_petalTwo_sub_petalOne K hn, neg_sub]

end Examples37

/-! ### 2. Congruence $\equiv_{f, c}$ and Theorem 3.8 (`\label{Irrrep2}`) -/

section Theorem38

/-- The congruence relation $\equiv_{f, c}$ on $A_{R_n}(e_1, e_2)$ (`main.tex` lines 564–565):
$p \equiv_{f, c} q \iff \exists r \in L_K(R_n),\, p - q = r f(c)$. -/
def anickModRel (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base) (f : Polynomial K)
    (p q : anickRoseSubalgebra K hn) : Prop :=
  ∃ r : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n),
    p.1 - q.1 = r * evalClosedPathVal K c f

/-- Equivalence setoid $\equiv_{f, c}$ on $A_{R_n}(e_1, e_2)$ (`main.tex` lines 564–565). -/
def anickModSetoid (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base) (f : Polynomial K) :
    Setoid (anickRoseSubalgebra K hn) where
  r := anickModRel K hn c f
  iseqv :=
    ⟨fun p ↦ ⟨0, by rw [sub_self, zero_mul]⟩,
     fun ⟨r, hr⟩ ↦ ⟨-r, by rw [neg_mul, ← hr, neg_sub]⟩,
     fun ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ ↦ ⟨r₁ + r₂, by rw [add_mul, ← h₁, ← h₂, sub_add_sub_cancel]⟩⟩

@[simp]
theorem anickModSetoid_rel_iff (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base) (f : Polynomial K)
    (p q : anickRoseSubalgebra K hn) :
    @HasEquiv.Equiv (anickRoseSubalgebra K hn)
        (@instHasEquivOfSetoid _ (anickModSetoid K hn c f)) p q ↔
      ∃ r : RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n),
        p.1 - q.1 = r * evalClosedPathVal K c f :=
  Iff.rfl

/-- Setoid of tail-equivalence on irrational infinite rays $E^\infty_{\mathrm{irr}}$. -/
def irrationalTailSetoid (V : Type u) [Quiver.{v} V] :
    Setoid {α : InfinitePath V // α.IsIrrational} where
  r α₁ α₂ := α₁.1.TailEquiv α₂.1
  iseqv := ⟨fun α ↦ .refl α.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem irrationalTailSetoid_rel_iff {V : Type u} [Quiver.{v} V]
    (α₁ α₂ : {α : InfinitePath V // α.IsIrrational}) :
    @HasEquiv.Equiv {α : InfinitePath V // α.IsIrrational}
        (@instHasEquivOfSetoid _ (irrationalTailSetoid V)) α₁ α₂ ↔
      α₁.1.TailEquiv α₂.1 :=
  Iff.rfl

/-- Disjoint parameter index for the three families of simple left $L_K(R_n)$-modules in
Theorem 3.8 (`\label{Irrrep2}`, `main.tex` lines 570–573). -/
inductive RoseSimpleFamilyIndex (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n) : Type w
  /-- Tail-equivalence class $[\alpha]$ of an irrational ray
  $\alpha \in (R_n)^\infty_{\mathrm{irr}}$. -/
  | irrational (q : Quotient (irrationalTailSetoid (WeightedRoseQuiver n)))
  /-- Pair $(f, \Pi_c)$ with $f \in \mathrm{Irr}(K[x])$ and $c \in SCP(R_n)$. -/
  | simpleClosed (f : ConstOneIrreducible K)
      (π : Quotient (cyclicRotationSetoid (WeightedRoseQuiver n)))
  /-- Triple $(c, f, [p])$ with $c \in C_s(R_n)$, $f \in \mathrm{Irr}(K[x])$, and
  $[0] \neq [p] \in A_{R_n}(e_1, e_2) / \equiv_{f, c}$. -/
  | twistedSimpleClosed (c : SpecialClosedPath hn) (f : ConstOneIrreducible K)
      (p : Quotient (anickModSetoid K hn c.1 f.1))
      (hp : p ≠ Quotient.mk (anickModSetoid K hn c.1 f.1) 0)

/-- The simple left $L_K(R_n)$-module corresponding to an index in `RoseSimpleFamilyIndex K hn`. -/
noncomputable def roseSimpleModule (K : Type w) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    RoseSimpleFamilyIndex K hn → Type w
  | .irrational q => ChenModule K q.out.1
  | .simpleClosed f π => SimpleClosedModule K π.out.path f.1
  | .twistedSimpleClosed c f p _ => TwistedSimpleClosedModule K hn c.1 f.1 p.out

/-- Additive group structure on `roseSimpleModule K hn i`. -/
noncomputable instance instAddCommGroupRoseSimpleModule (K : Type w) [Field K]
    {n : ℕ} (hn : 2 ≤ n) (i : RoseSimpleFamilyIndex K hn) :
    AddCommGroup (roseSimpleModule K hn i) :=
  match i with
  | .irrational q => inferInstanceAs (AddCommGroup (ChenModule K q.out.1))
  | .simpleClosed f π => inferInstanceAs (AddCommGroup (SimpleClosedModule K π.out.path f.1))
  | .twistedSimpleClosed c f p _ =>
      inferInstanceAs (AddCommGroup (TwistedSimpleClosedModule K hn c.1 f.1 p.out))

/-- Left $L_K(R_n)$-module structure on `roseSimpleModule K hn i`. -/
noncomputable instance instModuleRoseSimpleModule (K : Type w) [Field K]
    {n : ℕ} (hn : 2 ≤ n) (i : RoseSimpleFamilyIndex K hn) :
    Module (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)) (roseSimpleModule K hn i) :=
  match i with
  | .irrational q =>
      inferInstanceAs
        (Module (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)) (ChenModule K q.out.1))
  | .simpleClosed f π =>
      inferInstanceAs
        (Module (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
          (SimpleClosedModule K π.out.path f.1))
  | .twistedSimpleClosed c f p _ =>
      inferInstanceAs
        (Module (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
          (TwistedSimpleClosedModule K hn c.1 f.1 p.out))

/-- **Theorem 3.8(1)** (`\label{Irrrep2}`, `main.tex` line 573): every module in the three-part
family `roseSimpleModule K hn` is a simple left $L_K(R_n)$-module. -/
theorem isSimpleModule_roseSimpleModule {K : Type w} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (i : RoseSimpleFamilyIndex K hn) :
    IsSimpleModule (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
      (roseSimpleModule K hn i) := by
  cases i with
  | irrational q => exact isSimpleModule_chenModule_unital K q.out.1
  | simpleClosed f π => exact isSimpleModule_simpleClosedModule_unital π.out.isPrimitiveClosed f.2
  | twistedSimpleClosed c f p _ =>
      exact isSimpleModule_twistedSimpleClosedModule c.2 f.2 p.out

/-- Finite presentation of the simple-closed branch of `roseSimpleModule K hn`
(`main.tex` line 578). -/
theorem finitePresentation_roseSimpleModule_simpleClosed {K : Type w} [Field K] {n : ℕ}
    (hn : 2 ≤ n) (f : ConstOneIrreducible K)
    (π : Quotient (cyclicRotationSetoid (WeightedRoseQuiver n))) :
    Module.FinitePresentation (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
      (roseSimpleModule K hn (.simpleClosed f π)) :=
  finitePresentation_simpleClosedModule π.out.path (isConstOneIrreducible_iff.mp f.2).2

/-- Finite presentation of the twisted branch of `roseSimpleModule K hn` (`main.tex` line 578). -/
theorem finitePresentation_roseSimpleModule_twistedSimpleClosed {K : Type w} [Field K] {n : ℕ}
    (hn : 2 ≤ n) (c : SpecialClosedPath hn) (f : ConstOneIrreducible K)
    (p : Quotient (anickModSetoid K hn c.1 f.1))
    (hp : p ≠ Quotient.mk (anickModSetoid K hn c.1 f.1) 0) :
    Module.FinitePresentation (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
      (roseSimpleModule K hn (.twistedSimpleClosed c f p hp)) :=
  finitePresentation_twistedSimpleClosedModule c.1 f.2 p.out

/-- Non-finite-presentation of the irrational branch of `roseSimpleModule K hn`
(`main.tex` line 578). -/
theorem not_finitePresentation_roseSimpleModule_irrational {K : Type w} [Field K] {n : ℕ}
    (hn : 2 ≤ n) (q : Quotient (irrationalTailSetoid (WeightedRoseQuiver n))) :
    ¬ Module.FinitePresentation (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
        (roseSimpleModule K hn (.irrational q)) :=
  not_finitePresentation_chenModule_of_isIrrational K q.out.2

private theorem not_finitePresentation_equiv {R M₁ M₂ : Type*} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (h1 : ¬ Module.FinitePresentation R M₁) (h2 : Module.FinitePresentation R M₂)
    (e : M₁ ≃ₗ[R] M₂) : False :=
  h1 (Module.finitePresentation_of_surjective e.symm.toLinearMap e.symm.surjective
    (by rw [LinearEquiv.ker]; exact Submodule.fg_bot))

private theorem not_twisted_equiv_simpleClosed {K : Type w} [Field K] {n : ℕ} {hn : 2 ≤ n}
    {c : SpecialClosedPath hn} {f₂ : ConstOneIrreducible K}
    {p : Quotient (anickModSetoid K hn c.1 f₂.1)}
    (hp : p ≠ Quotient.mk (anickModSetoid K hn c.1 f₂.1) 0)
    {f₁ : ConstOneIrreducible K}
    (b : BundledSimpleClosedPath (WeightedRoseQuiver n))
    (e : TwistedSimpleClosedModule K hn c.1 f₂.1 p.out
      ≃ₗ[RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
        SimpleClosedModule K b.path f₁.1) : False := by
  rcases b with ⟨⟨⟩, α, hα⟩
  obtain ⟨_, _, r, hr⟩ :=
    (nonempty_twistedSimpleClosedModule_linearEquiv_simpleClosed_iff c.2 hα f₂.2 f₁.2 p.out).mp
      ⟨e⟩
  apply hp
  rw [← Quotient.out_eq p, Quotient.eq]
  exact ⟨r, by simpa using hr⟩

/-- **Theorem 3.8(2)** (`\label{Irrrep2}`, `main.tex` lines 570–582): the simple left
$L_K(R_n)$-modules `roseSimpleModule K hn i` are pairwise non-isomorphic. -/
theorem nonempty_roseSimpleModule_linearEquiv_iff {K : Type w} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (i₁ i₂ : RoseSimpleFamilyIndex K hn) :
    Nonempty (roseSimpleModule K hn i₁ ≃ₗ[
        RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
      roseSimpleModule K hn i₂) ↔ i₁ = i₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨LinearEquiv.refl _ _⟩⟩
  cases i₁ with
  | irrational q₁ =>
    cases i₂ with
    | irrational q₂ =>
      have htail : q₁.out.1.TailEquiv q₂.out.1 :=
        (nonempty_chenModule_unitalLinearEquiv_iff_tailEquiv K).mp ⟨e⟩
      congr 1
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, Quotient.eq]
      exact htail
    | simpleClosed f₂ π₂ =>
      exact False.elim (not_finitePresentation_equiv
        (not_finitePresentation_roseSimpleModule_irrational hn q₁)
        (finitePresentation_roseSimpleModule_simpleClosed hn f₂ π₂) e)
    | twistedSimpleClosed c₂ f₂ p₂ hp₂ =>
      exact False.elim (not_finitePresentation_equiv
        (not_finitePresentation_roseSimpleModule_irrational hn q₁)
        (finitePresentation_roseSimpleModule_twistedSimpleClosed hn c₂ f₂ p₂ hp₂) e)
  | simpleClosed f₁ π₁ =>
    cases i₂ with
    | irrational q₂ =>
      exact False.elim (not_finitePresentation_equiv
        (not_finitePresentation_roseSimpleModule_irrational hn q₂)
        (finitePresentation_roseSimpleModule_simpleClosed hn f₁ π₁) e.symm)
    | simpleClosed f₂ π₂ =>
      obtain ⟨hf, hπ⟩ :=
        (nonempty_simpleClosedModule_unitalLinearEquiv_iff_cyclicRotationSetoid
          π₁.out π₂.out f₁.2 f₂.2).mp ⟨e⟩
      have hf' : f₁ = f₂ := Subtype.ext hf
      have hπ' : π₁ = π₂ := by
        rw [← Quotient.out_eq π₁, ← Quotient.out_eq π₂]
        exact hπ
      subst hf' hπ'
      rfl
    | twistedSimpleClosed c₂ f₂ p₂ hp₂ =>
      exact False.elim (not_twisted_equiv_simpleClosed hp₂ π₁.out e.symm)
  | twistedSimpleClosed c₁ f₁ p₁ hp₁ =>
    cases i₂ with
    | irrational q₂ =>
      exact False.elim (not_finitePresentation_equiv
        (not_finitePresentation_roseSimpleModule_irrational hn q₂)
        (finitePresentation_roseSimpleModule_twistedSimpleClosed hn c₁ f₁ p₁ hp₁) e.symm)
    | simpleClosed f₂ π₂ =>
      exact False.elim (not_twisted_equiv_simpleClosed hp₁ π₂.out e)
    | twistedSimpleClosed c₂ f₂ p₂ hp₂ =>
      obtain ⟨hf, hc, r, hr⟩ :=
        (nonempty_twistedSimpleClosedModule_linearEquiv_iff c₁.2 c₂.2 f₁.2 f₂.2 p₁.out
          p₂.out).mp ⟨e⟩
      have hc' : c₁ = c₂ := Subtype.ext hc
      have hf' : f₁ = f₂ := Subtype.ext hf
      subst hc' hf'
      have hp' : p₁ = p₂ := by
        rw [← Quotient.out_eq p₁, ← Quotient.out_eq p₂, Quotient.eq]
        exact ⟨r, hr⟩
      subst hp'
      rfl

/-! ### 3. Explicit non-vacuity witnesses for all three Theorem 3.8 branches -/

/-- Non-vacuity witness for the irrational branch of Theorem 3.8 on $R_n$ (`n ≥ 2`). -/
noncomputable def roseSampleIrrationalIndex (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n) :
    RoseSimpleFamilyIndex K hn :=
  .irrational (Quotient.mk (irrationalTailSetoid (WeightedRoseQuiver n))
    ⟨roseIrrationalRay hn, isIrrational_roseIrrationalRay hn⟩)

/-- Non-vacuity witness for the simple-closed branch of Theorem 3.8 on $R_n$ (`n ≥ 2`). -/
noncomputable def roseSampleSimpleClosedIndex (K : Type w) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    RoseSimpleFamilyIndex K hn :=
  .simpleClosed ⟨1 - Polynomial.X, isConstOneIrreducible_one_sub_X (K := K)⟩
    (Quotient.mk (cyclicRotationSetoid (WeightedRoseQuiver n))
      ⟨WeightedRoseQuiver.base, (petalOne hn).toPath, Path.isPrimitiveClosed_toPath _⟩)

private theorem roseSampleTwisted_ne_zero (K : Type w) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Quotient.mk (anickModSetoid K hn (petalTwo hn).toPath (1 - Polynomial.X))
        (polyPetalOneElement K hn Polynomial.X) ≠
      Quotient.mk (anickModSetoid K hn (petalTwo hn).toPath (1 - Polynomial.X)) 0 := by
  intro heq
  obtain ⟨r, hr⟩ := Quotient.eq.mp heq
  have hc : IsSpecialClosedPath hn (petalTwo hn).toPath :=
    isSpecialClosedPath_iff.mpr ⟨Path.nil, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), rfl⟩
  have hne := polyPetalOne_ne_mul_one_sub_specialClosed (K := K) hn hc Polynomial.X_ne_zero r
  apply hne
  simpa using hr

/-- Non-vacuity witness for the twisted simple-closed branch of Theorem 3.8 on $R_n$ (`n ≥ 2`). -/
noncomputable def roseSampleTwistedIndex (K : Type w) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    RoseSimpleFamilyIndex K hn :=
  .twistedSimpleClosed
    ⟨(petalTwo hn).toPath,
      isSpecialClosedPath_iff.mpr ⟨Path.nil, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), rfl⟩⟩
    ⟨(1 : Polynomial K) - Polynomial.X, isConstOneIrreducible_one_sub_X⟩
    (Quotient.mk (anickModSetoid K hn (petalTwo hn).toPath (1 - Polynomial.X))
      (polyPetalOneElement K hn Polynomial.X))
    (roseSampleTwisted_ne_zero K hn)

/-- Explicit pairwise non-isomorphism and simplicity witness across all three branches of
Theorem 3.8 over $R_n$ (`n ≥ 2`). -/
theorem roseSample_branches_nonIso (K : Type w) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    IsSimpleModule (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
        (roseSimpleModule K hn (roseSampleIrrationalIndex K hn)) ∧
      IsSimpleModule (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
        (roseSimpleModule K hn (roseSampleSimpleClosedIndex K hn)) ∧
      IsSimpleModule (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n))
        (roseSimpleModule K hn (roseSampleTwistedIndex K hn)) ∧
      IsEmpty (roseSimpleModule K hn (roseSampleIrrationalIndex K hn) ≃ₗ[
          RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
        roseSimpleModule K hn (roseSampleSimpleClosedIndex K hn)) ∧
      IsEmpty (roseSimpleModule K hn (roseSampleIrrationalIndex K hn) ≃ₗ[
          RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
        roseSimpleModule K hn (roseSampleTwistedIndex K hn)) ∧
      IsEmpty (roseSimpleModule K hn (roseSampleSimpleClosedIndex K hn) ≃ₗ[
          RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)]
        roseSimpleModule K hn (roseSampleTwistedIndex K hn)) := by
  refine ⟨isSimpleModule_roseSimpleModule hn _, isSimpleModule_roseSimpleModule hn _,
    isSimpleModule_roseSimpleModule hn _, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have h := (nonempty_roseSimpleModule_linearEquiv_iff hn _ _).mp ⟨e⟩
    cases h
  · have h := (nonempty_roseSimpleModule_linearEquiv_iff hn _ _).mp ⟨e⟩
    cases h
  · have h := (nonempty_roseSimpleModule_linearEquiv_iff hn _ _).mp ⟨e⟩
    cases h

end Theorem38

end Papers.arxiv_2103_00698
