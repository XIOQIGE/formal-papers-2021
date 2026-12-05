module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864v4,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/S021919972350013X. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06864.DoubleTableaux

/-!
# Top-Minor $\Delta$-Factorization and Saturation of the Standard-Monomial Span

Properties of the weight-$0$ top-left $h$-minor sequence $(h, \dots, 1 \mid 1, \dots, h)$, its
image $\Delta = Q_h^R((h, \dots, 1 \mid 1, \dots, h)) \in \mathfrak{C}^R$, and $\Delta^n$-saturation
of the $R$-span of standard monomials over any commutative integral domain $R$, formalized under
standard Lean axioms:

1. **Top minor sequence and determinant factorization of $\Delta$**:
   the weight-$0$ top-left $h$-minor `topMinorSeq`, its image `deltaPoly`, explicit factorization
   $\Delta = \det(a^{(0)}_{il})_{i,l < h} \det(b^{(0)}_{jl})_{j,l < h}$
   (`deltaPoly_eq_det_mul_det`), and non-vanishing over nontrivial commutative rings
   (`deltaPoly_ne_zero`).
2. **Leading-factor extraction and $\Delta^n$-saturation**:
   preservation and reflection of standardness when prepending `maxElemOfMinor (topMinorSeq ...)`
   (`isStandardElemWord_cons_topMinorSeq_iff`), leading-factor extraction for $\Delta \cdot f$
   (`topMinorSeq_head_of_mem_support_deltaPoly_mul`), and saturation of
   $\mathrm{span}_R\,Q_h^R(\mathcal{SM}(\mathcal{J}_h))$ under multiplication by $\Delta^n$ over
   any integral domain $R$ (`mem_standardSpan_of_deltaPoly_pow_mul_mem`).

## Main declarations

- `Papers.arxiv_2108_06864.topMinorSeq`, `Papers.arxiv_2108_06864.deltaPoly`
- `Papers.arxiv_2108_06864.deltaPoly_eq_det_mul_det`,
  `Papers.arxiv_2108_06864.deltaPoly_ne_zero`
- `Papers.arxiv_2108_06864.isStandardElemWord_cons_topMinorSeq_iff`,
  `Papers.arxiv_2108_06864.topMinorSeq_head_of_mem_support_deltaPoly_mul`
- `Papers.arxiv_2108_06864.mem_standardSpan_of_deltaPoly_pow_mul_mem`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (*Commun. Contemp. Math.* **26** (2024), Paper
  No. 2350013):
  - Section 4 ("Invariant theory for $J_\infty(\mathrm{GL}_h(K))$", Theorem 4.5,
    $\Delta = Q_h((h, \dots, 1 \mid 1, \dots, h))$): `topMinorSeq`, `deltaPoly`,
    `deltaPoly_eq_det_mul_det`, `deltaPoly_ne_zero`,
    `isStandardElemWord_cons_topMinorSeq_iff`, `topMinorSeq_head_of_mem_support_deltaPoly_mul`,
    `mem_standardSpan_of_deltaPoly_pow_mul_mem`.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

open scoped Matrix

private lemma strictMono_fin_val_ge {m n : ℕ} (f : Fin m ↪o Fin n) :
    ∀ i : Fin m, i.1 ≤ (f i).1 := by
  suffices ∀ (k : ℕ) (hk : k < m), k ≤ (f ⟨k, hk⟩).1 from fun i ↦ this i.1 i.2
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hle := ih hk'
    have hlt : (f ⟨k, hk'⟩).1 < (f ⟨k + 1, hk⟩).1 :=
      f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    omega

private lemma multiset_filter_sum_delta {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    (P : α → Prop) [DecidablePred P] :
    (∑ i ∈ s, f i).filter P = ∑ i ∈ s, (f i).filter P := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons ha, Multiset.filter_add, ih, Finset.sum_cons ha]

/-- The weight-$0$ top-left $h$-minor sequence $(h, \dots, 1 \mid 1, \dots, h)$ for
$1 \le h \le p, q$. -/
def topMinorSeq {p q h : ℕ} (hh : 1 ≤ h) (hp : h ≤ p) (hq : h ≤ q) : ArcMinorSeq p q where
  sz := h
  sz_pos := hh
  wt := 0
  u := Fin.castLEOrderEmb hp
  v := Fin.castLEOrderEmb hq

/-- Definitional unfolding of `topMinorSeq`. -/
theorem topMinorSeq_def {p q h : ℕ} (hh : 1 ≤ h) (hp : h ≤ p) (hq : h ≤ q) :
    topMinorSeq hh hp hq =
      ⟨h, hh, 0, Fin.castLEOrderEmb hp, Fin.castLEOrderEmb hq⟩ := rfl

@[simp, grind =] theorem topMinorSeq_sz {p q h : ℕ} (hh : 1 ≤ h) (hp : h ≤ p) (hq : h ≤ q) :
    (topMinorSeq hh hp hq).sz = h := rfl

@[simp, grind =] theorem topMinorSeq_wt {p q h : ℕ} (hh : 1 ≤ h) (hp : h ≤ p) (hq : h ≤ q) :
    (topMinorSeq hh hp hq).wt = 0 := rfl

/-- Row-index embedding of `topMinorSeq` sends `i` to `Fin.castLE hp i`. -/
theorem topMinorSeq_u_apply {p q h : ℕ} (hh : 1 ≤ h) (hp : h ≤ p) (hq : h ≤ q)
    (i : Fin (topMinorSeq hh hp hq).sz) :
    (topMinorSeq hh hp hq).u i = Fin.castLE hp i := rfl

/-- Column-index embedding of `topMinorSeq` sends `i` to `Fin.castLE hq i`. -/
theorem topMinorSeq_v_apply {p q h : ℕ} (hh : 1 ≤ h) (hp : h ≤ p) (hq : h ≤ q)
    (i : Fin (topMinorSeq hh hp hq).sz) :
    (topMinorSeq hh hp hq).v i = Fin.castLE hq i := rfl

/-- The invariant determinant $\Delta = Q_h^R((h, \dots, 1 \mid 1, \dots, h)) \in \mathfrak{C}^R$
for $h \le p, q$ (equal to $1$ when $h = 0$). -/
noncomputable def deltaPoly (R : Type*) [CommRing R] {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    ArcBPoly R p q h :=
  if hh : 1 ≤ h then qHom R p q h (quotEvalMinorWord R p q h [topMinorSeq hh hp hq]) else 1

/-- Definitional unfolding of `deltaPoly`. -/
theorem deltaPoly_def (R : Type*) [CommRing R] {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    deltaPoly R hp hq =
      if hh : 1 ≤ h then qHom R p q h (quotEvalMinorWord R p q h [topMinorSeq hh hp hq]) else 1 :=
  rfl

/-- Evaluation of `deltaPoly` for $1 \le h$. -/
theorem deltaPoly_of_one_le (R : Type*) [CommRing R] {p q h : ℕ}
    (hh : 1 ≤ h) (hp : h ≤ p) (hq : h ≤ q) :
    deltaPoly R hp hq = qHom R p q h (quotEvalMinorWord R p q h [topMinorSeq hh hp hq]) := by
  simp [deltaPoly, hh]

@[simp, grind =]
theorem deltaPoly_zero (R : Type*) [CommRing R] {p q : ℕ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    deltaPoly R hp hq = 1 := by
  simp [deltaPoly]

/-- Determinant factorization $\Delta = \det(a^{(0)}_{il})_{i,l < h} \det(b^{(0)}_{jl})_{j,l < h}$
in $\mathfrak{B}^R$. -/
theorem deltaPoly_eq_det_mul_det (R : Type*) [CommRing R] {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    deltaPoly R hp hq =
      Matrix.det (Matrix.of fun i l : Fin h ↦ arcA (R := R) (Fin.castLE hp i) l 0) *
        Matrix.det (Matrix.of fun j l : Fin h ↦ arcB (R := R) (Fin.castLE hq j) l 0) := by
  by_cases hh : 1 ≤ h
  · simp only [deltaPoly, hh, ↓reduceDIte, qHom_quotEvalMinorWord, evalMinorWord_cons,
      evalMinorWord_nil, mul_one, ArcMinorSeq.eval_def, arcBPartial_zero, minorPoly_def,
      topMinorSeq]
    let A : Matrix (Fin h) (Fin h) (ArcBPoly R p q h) :=
      Matrix.of fun i l ↦ arcA (Fin.castLE hp i) l 0
    let B : Matrix (Fin h) (Fin h) (ArcBPoly R p q h) :=
      Matrix.of fun j l ↦ arcB (Fin.castLE hq j) l 0
    have hprod : ((tildeQHom R p q h).toRingHom.mapMatrix
        (Matrix.of fun a b : Fin h ↦
          arcX (R := R) (Fin.castLEOrderEmb hp a) (Fin.castLEOrderEmb hq b) 0)) = A * Bᵀ := by
      ext a b; simp [A, B, Matrix.mul_apply]
    change (tildeQHom R p q h).toRingHom (Matrix.det _) = A.det * B.det
    rw [RingHom.map_det, hprod, Matrix.det_mul, Matrix.det_transpose]
  · have hh0 : h = 0 := by omega
    subst hh0; simp [deltaPoly]

/-- Over any nontrivial commutative ring $R$, $\Delta \ne 0$ in $\mathfrak{B}^R$. -/
theorem deltaPoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {p q h : ℕ}
    (hp : h ≤ p) (hq : h ≤ q) : deltaPoly R hp hq ≠ 0 := by
  by_cases hh : 1 ≤ h
  · rw [deltaPoly_of_one_le R hh hp hq]
    let J₀ := topMinorSeq hh hp hq
    have hstd : IsStandardElemWord [maxElemOfMinor J₀] :=
      ⟨fun _ h ↦ absurd h (by simp), fun _ ↦ by simp, fun _ h ↦ absurd h (by simp)⟩
    have hsz : ∀ E ∈ [maxElemOfMinor J₀], E.sz ≤ h := by
      rintro E hE; rw [List.mem_singleton.mp hE]; exact le_rfl
    have hne := qHom_quotEvalMinorWord_ne_zero R [maxElemOfMinor J₀] hstd hsz
    simpa only [List.map_cons, List.map_nil, maxElemOfMinor_norm] using hne
  · have hh0 : h = 0 := by omega
    subst hh0; rw [deltaPoly_zero]; exact one_ne_zero

/-- Prepending `maxElemOfMinor (topMinorSeq ...)` preserves and reflects standardness for element
words whose factors have size at most $h$. -/
theorem isStandardElemWord_cons_topMinorSeq_iff {p q h : ℕ} (hh : 1 ≤ h)
    (hp : h ≤ p) (hq : h ≤ q) (es : List (ArcElemSeq p q)) (hsz : ∀ E ∈ es, E.sz ≤ h) :
    IsStandardElemWord (maxElemOfMinor (topMinorSeq hh hp hq) :: es) ↔
      IsStandardElemWord es := by
  let J₀ := topMinorSeq hh hp hq
  let E₀ := maxElemOfMinor J₀
  have hdom_max : ∀ (J : ArcMinorSeq p q), J.sz ≤ h → E₀.DomLE (maxElemOfMinor J) := fun J hJ ↦ by
    refine ⟨hJ, fun i ↦ ⟨?_, Or.inr ⟨rfl, Fin.le_def.mpr (strictMono_fin_val_ge J.v i)⟩⟩⟩
    have hE0k : E₀.k ⟨i.1, lt_of_lt_of_le i.2 hJ⟩ = 0 := by
      change (if _ = (topMinorSeq hh hp hq).sz - 1 then (topMinorSeq hh hp hq).wt else 0) = 0
      rw [topMinorSeq_wt]; exact ite_self 0
    by_cases hk0 : (maxElemOfMinor J).k i = 0
    · exact Or.inr ⟨hE0k.trans hk0.symm, Fin.le_def.mpr (strictMono_fin_val_ge J.u i)⟩
    · exact Or.inl (hE0k ▸ Nat.pos_of_ne_zero hk0)
  constructor
  · intro hstd
    refine ⟨fun a ha ↦ ?_, fun h0 ↦ ?_, fun a ha E' hnorm hdom ↦ ?_⟩
    · simpa using hstd.1 (a + 1) (Nat.succ_lt_succ ha)
    · exact le_antisymm (le_maxElemOfMinor rfl)
        (hstd.2.2 0 (Nat.succ_lt_succ h0) (maxElemOfMinor es[0].norm) (maxElemOfMinor_norm _)
          (hdom_max es[0].norm (hsz _ (List.getElem_mem h0))))
    · exact hstd.2.2 (a + 1) (Nat.succ_lt_succ ha) E' hnorm hdom
  · intro hstd
    refine ⟨fun a ha ↦ ?_, fun _ ↦ by simp, fun a ha E' hnorm hdom ↦ ?_⟩
    · cases a with
      | zero =>
        have h0 : 0 < es.length := Nat.lt_of_succ_lt_succ ha
        change E₀.DomLE es[0]; rw [hstd.2.1 h0]
        exact hdom_max es[0].norm (hsz _ (List.getElem_mem h0))
      | succ a => simpa using hstd.1 a (Nat.lt_of_succ_lt_succ ha)
    · cases a with
      | zero =>
        have h0 : 0 < es.length := Nat.lt_of_succ_lt_succ ha
        change E' ≤ es[0]; rw [hstd.2.1 h0]; exact le_maxElemOfMinor hnorm
      | succ a => exact hstd.2.2 a (Nat.lt_of_succ_lt_succ ha) E' hnorm hdom

private lemma mem_support_deltaPoly_iff {R : Type*} [CommRing R] {p q h : ℕ}
    (hh : 1 ≤ h) (hp : h ≤ p) (hq : h ≤ q) {ν : ArcBVar p q h →₀ ℕ}
    (hν : ν ∈ (deltaPoly R hp hq).support) :
    ∃ (π_s π_t : Equiv.Perm (Fin h)),
      ν = (∑ l : Fin h, Finsupp.single (ArcBVar.a (Fin.castLE hp (π_s l)) l 0) 1) +
        (∑ l : Fin h, Finsupp.single (ArcBVar.b (Fin.castLE hq (π_t l)) l 0) 1) := by
  have hmap : deltaPoly R hp hq =
      MvPolynomial.map (Int.castRingHom R) (deltaPoly ℤ hp hq) := by
    rw [deltaPoly_of_one_le R hh hp hq, deltaPoly_of_one_le ℤ hh hp hq,
      qHom_quotEvalMinorWord, qHom_quotEvalMinorWord, map_tildeQHom, map_evalMinorWord]
  rw [hmap] at hν
  have hν_int : ν ∈ (deltaPoly ℤ hp hq).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hν
    exact MvPolynomial.mem_support_iff.mpr fun hz ↦ hν (by rw [hz, map_zero])
  rw [deltaPoly_of_one_le ℤ hh hp hq, qHom_quotEvalMinorWord, evalMinorWord_cons,
    evalMinorWord_nil, mul_one] at hν_int
  obtain ⟨s, σ, ks, ls, hwt, rfl⟩ := mem_support_tildeQHom_eval hν_int
  rw [topMinorSeq_wt] at hwt
  have hk0 : ∀ a, ks a = 0 := fun a ↦ Nat.eq_zero_of_le_zero <|
    le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)) (by omega)
  have hl0 : ∀ b, ls b = 0 := fun b ↦ Nat.eq_zero_of_le_zero <|
    le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)) (by omega)
  let sPerm : Equiv.Perm (Fin h) :=
    Equiv.ofBijective (fun a : Fin h ↦ s a)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ hab ↦ s.injective hab, rfl⟩)
  let tPerm : Equiv.Perm (Fin h) :=
    Equiv.ofBijective (fun b : Fin h ↦ s (σ b))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ hab ↦ σ.injective (s.injective hab), rfl⟩)
  refine ⟨sPerm.symm, tPerm.symm, ?_⟩
  rw [minorTermMonomial_def]
  refine congr_arg₂ (· + ·) ?_ ?_
  · change (∑ a : Fin h,
        Finsupp.single (ArcBVar.a (Fin.castLE hp a) (s a) (ks a)) 1) =
      ∑ l : Fin h, Finsupp.single (ArcBVar.a (Fin.castLE hp (sPerm.symm l)) l 0) 1
    rw [← Equiv.sum_comp sPerm (fun l ↦
      Finsupp.single (ArcBVar.a (Fin.castLE hp (sPerm.symm l)) l 0) 1)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hs_eq : sPerm a = s a := rfl
    rw [sPerm.symm_apply_apply, hs_eq, hk0 a]
  · change (∑ b : Fin h,
        Finsupp.single (ArcBVar.b (Fin.castLE hq b) (s (σ b)) (ls b)) 1) =
      ∑ l : Fin h, Finsupp.single (ArcBVar.b (Fin.castLE hq (tPerm.symm l)) l 0) 1
    rw [← Equiv.sum_comp tPerm (fun l ↦
      Finsupp.single (ArcBVar.b (Fin.castLE hq (tPerm.symm l)) l 0) 1)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have ht_eq : tPerm b = s (σ b) := rfl
    rw [tPerm.symm_apply_apply, ht_eq, hl0 b]

/-- If the leading monomial of $Q_h^R(J_1 \cdots J_m)$ lies in the support of $\Delta \cdot f$,
then $E_1 = \mathrm{maxElemOfMinor}(h, \dots, 1 \mid 1, \dots, h)$. -/
theorem topMinorSeq_head_of_mem_support_deltaPoly_mul {R : Type*} [CommRing R]
    {p q h : ℕ} (hh : 1 ≤ h) (hp : h ≤ p) (hq : h ≤ q)
    (es : List (ArcElemSeq p q)) (hstd : IsStandardElemWord es) (hsz : ∀ E ∈ es, E.sz ≤ h)
    (f : ArcBPoly R p q h)
    (hmem : doubleTableauEquivMonomial p q h (tableauOfElemWord es hstd hsz) ∈
      (deltaPoly R hp hq * f).support) :
    ∃ es' : List (ArcElemSeq p q), es = maxElemOfMinor (topMinorSeq hh hp hq) :: es' := by
  obtain ⟨ν₁, hν₁, ν₂, _, hsum⟩ :=
    Finset.mem_add.mp (MvPolynomial.support_mul (deltaPoly R hp hq) f hmem)
  obtain ⟨π_s, π_t, rfl⟩ := mem_support_deltaPoly_iff hh hp hq hν₁
  let T := tableauOfElemWord es hstd hsz
  have hT_eq : DoubleTableau.ofMonomial T.toMonomial = T := DoubleTableau.ofMonomial_toMonomial T
  have hsum' : (∑ l : Fin h, Finsupp.single (ArcBVar.a (Fin.castLE hp (π_s l)) l 0) 1) +
      (∑ l : Fin h, Finsupp.single (ArcBVar.b (Fin.castLE hq (π_t l)) l 0) 1) + ν₂ =
      T.toMonomial := hsum.trans (doubleTableauEquivMonomial_apply _)
  have hmem_colA : ∀ l : Fin h, ArcBVar.a (q := q) (Fin.castLE hp (π_s l)) l 0 ∈
      T.toMonomial.toMultiset.filter (isColAVar l) := fun l ↦ by
    rw [← hsum', Finsupp.toMultiset_add, Multiset.filter_add, Multiset.mem_add]
    left; rw [Finsupp.toMultiset_add, Multiset.filter_add, Multiset.mem_add]
    left; rw [Finsupp.toMultiset_sum, multiset_filter_sum_delta]
    exact Multiset.mem_sum.mpr ⟨l, Finset.mem_univ l, by simp [Finsupp.toMultiset_single]⟩
  have hmem_colB : ∀ l : Fin h, ArcBVar.b (p := p) (Fin.castLE hq (π_t l)) l 0 ∈
      T.toMonomial.toMultiset.filter (isColBVar l) := fun l ↦ by
    rw [← hsum', Finsupp.toMultiset_add, Multiset.filter_add, Multiset.mem_add]
    left; rw [Finsupp.toMultiset_add, Multiset.filter_add, Multiset.mem_add]
    right; rw [Finsupp.toMultiset_sum, multiset_filter_sum_delta]
    exact Multiset.mem_sum.mpr ⟨l, Finset.mem_univ l, by simp [Finsupp.toMultiset_single]⟩
  have hlenA_pos : ∀ l : Fin h, 0 < (monomialColAList T.toMonomial l).length := fun l ↦
    List.length_pos_of_mem (by rw [monomialColAList_def, Multiset.mem_sort]; exact hmem_colA l)
  have hlenB_pos : ∀ l : Fin h, 0 < (monomialColBList T.toMonomial l).length := fun l ↦
    List.length_pos_of_mem (by rw [monomialColBList_def, Multiset.mem_sort]; exact hmem_colB l)
  have hm_pos : 0 < es.length := by
    have hm1 : (DoubleTableau.ofMonomial T.toMonomial).m = T.m := congr_arg DoubleTableau.m hT_eq
    have h0 : 0 < (DoubleTableau.ofMonomial T.toMonomial).m := by
      rw [DoubleTableau.ofMonomial_m, monomialRowCount_def]
      exact lt_of_lt_of_le (hlenA_pos ⟨0, hh⟩) (le_trans (le_max_left _ _)
        (Finset.le_sup (f := fun l : Fin h ↦
          max (monomialColAList T.toMonomial l).length (monomialColBList T.toMonomial l).length)
          (Finset.mem_univ (⟨0, hh⟩ : Fin h))))
    rw [hm1, tableauOfElemWord_m] at h0; exact h0
  rcases es with _ | ⟨E₁, es'⟩; · simp at hm_pos
  have hE₁_max : E₁ = maxElemOfMinor E₁.norm := by simpa using hstd.2.1 hm_pos
  let J₁ := E₁.norm
  have hget0_le : ∀ (M : Multiset (ArcBVar p q h)) (v : ArcBVar p q h), v ∈ M →
      ∀ hlen : 0 < (M.sort (· ≤ ·)).length,
        listGetEntry (M.sort (· ≤ ·)) 0 ≤ (v : ArcBEntry p q h) := fun M v hv hlen ↦ by
    rw [listGetEntry_of_lt _ hlen, WithTop.coe_le_coe]
    rcases List.mem_iff_getElem.mp ((Multiset.mem_sort (r := (· ≤ ·))).mpr hv) with ⟨idx, hidx, rfl⟩
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ (· ≤ ·)) 0 idx hlen hidx hpos
  have hy_le : ∀ l : Fin h, T.y ⟨0, hm_pos⟩ l ≤
      (ArcBVar.a (q := q) (Fin.castLE hp (π_s l)) l 0 : ArcBEntry p q h) := fun l ↦ by
    rw [DoubleTableau.y_congr hT_eq.symm (s₁ := ⟨0, hm_pos⟩) (s₂ := ⟨0, hT_eq.symm ▸ hm_pos⟩) rfl l,
      DoubleTableau.ofMonomial_y, monomialColAList_def]
    exact hget0_le _ _ (hmem_colA l) (hlenA_pos l)
  have hz_le : ∀ l : Fin h, T.z ⟨0, hm_pos⟩ l ≤
      (ArcBVar.b (p := p) (Fin.castLE hq (π_t l)) l 0 : ArcBEntry p q h) := fun l ↦ by
    rw [DoubleTableau.z_congr hT_eq.symm (s₁ := ⟨0, hm_pos⟩) (s₂ := ⟨0, hT_eq.symm ▸ hm_pos⟩) rfl l,
      DoubleTableau.ofMonomial_z, monomialColBList_def]
    exact hget0_le _ _ (hmem_colB l) (hlenB_pos l)
  have hE₁_sz : E₁.sz = h := by
    apply le_antisymm (hsz E₁ (by simp))
    by_contra hlt
    have h1 := hy_le ⟨E₁.sz, not_le.mp hlt⟩
    rw [tableauOfElemWord_y] at h1
    simp only [List.getElem_cons_zero, lt_irrefl, ↓reduceDIte] at h1
    exact absurd h1 (not_le_of_gt (WithTop.coe_lt_top _))
  have h_eq_field : ∀ {X Y : ArcElemSeq p q} (heq : X = Y) {i : ℕ} (hx : i < X.sz) (hy : i < Y.sz),
      (X.u ⟨i, hx⟩ : ℕ) = (Y.u ⟨i, hy⟩ : ℕ) ∧ (X.v ⟨i, hx⟩ : ℕ) = (Y.v ⟨i, hy⟩ : ℕ) ∧
        X.k ⟨i, hx⟩ = Y.k ⟨i, hy⟩ := by rintro X _ rfl _ _ _; exact ⟨rfl, rfl, rfl⟩
  have hu_le : ∀ l : Fin h, (J₁.u ⟨l.1, hE₁_sz ▸ l.2⟩ : ℕ) ≤ (π_s l : ℕ) := fun l ↦ by
    have h1 := hy_le l; rw [tableauOfElemWord_y] at h1
    have hl : l.1 < (E₁ :: es')[0].sz := by simp [hE₁_sz]
    simp only [hl, ↓reduceDIte, WithTop.coe_le_coe, ArcBVar.a_le_a_same_col_iff] at h1
    rcases (h1 : pairLE (E₁.u _, E₁.k _) (Fin.castLE hp (π_s l), 0)) with hlt0 | ⟨_, hle_u⟩
    · exact absurd hlt0 (Nat.not_lt_zero _)
    · dsimp only [List.getElem_cons_zero] at hle_u
      exact ((h_eq_field hE₁_max _ (hE₁_sz ▸ l.2)).1.symm.trans_le hle_u)
  have hv_le : ∀ l : Fin h, (J₁.v ⟨l.1, hE₁_sz ▸ l.2⟩ : ℕ) ≤ (π_t l : ℕ) := fun l ↦ by
    have h1 := hz_le l; rw [tableauOfElemWord_z] at h1
    have hl : l.1 < (E₁ :: es')[0].sz := by simp [hE₁_sz]
    simp only [hl, ↓reduceDIte, WithTop.coe_le_coe, ArcBVar.b_le_b_same_col_iff] at h1
    rcases (h1 : pairLE (E₁.v _, E₁.l _) (Fin.castLE hq (π_t l), 0)) with hlt0 | ⟨_, hle_v⟩
    · exact absurd hlt0 (Nat.not_lt_zero _)
    · dsimp only [List.getElem_cons_zero] at hle_v
      exact ((h_eq_field hE₁_max _ (hE₁_sz ▸ l.2)).2.1.symm.trans_le hle_v)
  have hperm_id : ∀ {m : ℕ} (f : Fin E₁.sz ↪o Fin m) (π : Equiv.Perm (Fin h)),
      (∀ l : Fin h, (f ⟨l.1, hE₁_sz ▸ l.2⟩ : ℕ) ≤ (π l : ℕ)) →
      ∀ l : Fin h, (f ⟨l.1, hE₁_sz ▸ l.2⟩ : ℕ) = l.1 := fun f π hle l ↦ by
    have hid_le : ∀ x : Fin h, x.1 ≤ (f ⟨x.1, hE₁_sz ▸ x.2⟩ : ℕ) :=
      fun x ↦ strictMono_fin_val_ge f ⟨x.1, hE₁_sz ▸ x.2⟩
    have hsum_eq : (∑ x : Fin h, x.1) = ∑ x : Fin h, (f ⟨x.1, hE₁_sz ▸ x.2⟩ : ℕ) :=
      le_antisymm (Finset.sum_le_sum fun x _ ↦ hid_le x)
        ((Finset.sum_le_sum fun x _ ↦ hle x).trans_eq (Equiv.sum_comp π fun x : Fin h ↦ x.1))
    exact ((Finset.sum_eq_sum_iff_of_le fun x _ ↦ hid_le x).mp hsum_eq l (Finset.mem_univ l)).symm
  have hwt0 : J₁.wt = 0 := by
    have h1 := hy_le ⟨h - 1, by omega⟩; rw [tableauOfElemWord_y] at h1
    have hl : h - 1 < (E₁ :: es')[0].sz := by simp [hE₁_sz]; omega
    simp only [hl, ↓reduceDIte, WithTop.coe_le_coe, ArcBVar.a_le_a_same_col_iff] at h1
    have hk_eq : E₁.k ⟨h - 1, by omega⟩ = 0 := by
      rcases (h1 : pairLE (E₁.u _, E₁.k _) (Fin.castLE hp _, 0)) with hlt0 | ⟨hk0, _⟩
      · exact absurd hlt0 (Nat.not_lt_zero _)
      · exact hk0
    have hmax_k : E₁.k ⟨h - 1, by omega⟩ = J₁.wt := by
      have hlt_max : h - 1 < (maxElemOfMinor J₁).sz := by
        change h - 1 < E₁.sz; omega
      rw [(h_eq_field hE₁_max _ hlt_max).2.2]
      change (if h - 1 = J₁.sz - 1 then J₁.wt else 0) = J₁.wt
      have hszJ : J₁.sz = h := hE₁_sz; simp [hszJ]
    exact hmax_k.symm.trans hk_eq
  have hJ₁_eq : J₁ = topMinorSeq hh hp hq := by
    have heq_of_fields : ∀ (K : ArcMinorSeq p q) (hKsz : K.sz = h) (hKwt : K.wt = 0),
        (∀ l : Fin h, (K.u ⟨l.1, hKsz.symm ▸ l.2⟩ : ℕ) = l.1) →
        (∀ l : Fin h, (K.v ⟨l.1, hKsz.symm ▸ l.2⟩ : ℕ) = l.1) →
        K = topMinorSeq hh hp hq := by
      rintro ⟨sz, hpos, wt, u, v⟩ hKsz hKwt hu hv
      dsimp only at hKsz hKwt hu hv; subst hKsz; subst hKwt
      rw [topMinorSeq_def]; congr 1
      · exact RelEmbedding.ext fun l ↦ Fin.ext (hu l)
      · exact RelEmbedding.ext fun l ↦ Fin.ext (hv l)
    exact heq_of_fields J₁ (E₁.norm_sz.trans hE₁_sz) hwt0
      (hperm_id J₁.u π_s hu_le) (hperm_id J₁.v π_t hv_le)
  exact ⟨es', by rw [hE₁_max, show E₁.norm = J₁ from rfl, hJ₁_eq]⟩

/-- Saturation of the $R$-span of standard monomials under multiplication by $\Delta^n$ over any
commutative integral domain $R$: if
$\Delta^n f \in \mathrm{span}_R\,Q_h^R(\mathcal{SM}(\mathcal{J}_h))$, then
$f \in \mathrm{span}_R\,Q_h^R(\mathcal{SM}(\mathcal{J}_h))$. -/
theorem mem_standardSpan_of_deltaPoly_pow_mul_mem (R : Type*) [CommRing R] [IsDomain R]
    {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) (n : ℕ) (f : ArcBPoly R p q h)
    (hmem : deltaPoly R hp hq ^ n * f ∈
      Submodule.span R (Set.range fun x : {js : List (ArcMinorSeq p q) //
        IsStandardMinorWord js ∧ ∀ J ∈ js, J.sz ≤ h} ↦
        qHom R p q h (quotEvalMinorWord R p q h x.1))) :
    f ∈ Submodule.span R (Set.range fun x : {js : List (ArcMinorSeq p q) //
        IsStandardMinorWord js ∧ ∀ J ∈ js, J.sz ≤ h} ↦
        qHom R p q h (quotEvalMinorWord R p q h x.1)) := by
  classical
  let stdSpan := Submodule.span R (Set.range (evalStdMinorWord R p q h))
  change deltaPoly R hp hq ^ n * f ∈ stdSpan at hmem
  change f ∈ stdSpan
  have hstep : ∀ g : ArcBPoly R p q h, deltaPoly R hp hq * g ∈ stdSpan → g ∈ stdSpan := by
    intro g hg
    by_cases hh : 1 ≤ h
    · rw [Finsupp.mem_span_range_iff_exists_finsupp] at hg
      rcases hg with ⟨c, hc⟩
      have hcard_ind : ∀ (k : ℕ) (g : ArcBPoly R p q h) (c : StdMinorWord p q h →₀ R),
          c.support.card ≤ k →
          c.sum (fun x r ↦ r • evalStdMinorWord R p q h x) = deltaPoly R hp hq * g →
          g ∈ stdSpan := by
        intro k; induction k with
        | zero =>
          intro g c hcard hsum
          rw [Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)),
            Finsupp.sum_zero_index] at hsum
          rw [(mul_eq_zero.mp hsum.symm).resolve_left (deltaPoly_ne_zero R hp hq)]
          exact Submodule.zero_mem _
        | succ k ih =>
          intro g c hcard hsum
          by_cases hne_supp : c.support.Nonempty
          · obtain ⟨x_max, hx_max_s, hx_max_eq⟩ := Finset.mem_image.mp
              (Finset.max'_mem (c.support.image (stdTableauOf p q h))
                (hne_supp.image (stdTableauOf p q h)))
            let e_max := (standardMonomialEquiv p q h).symm x_max
            have hmap_max : e_max.1.map ArcElemSeq.norm = x_max.1 :=
              congr_arg Subtype.val ((standardMonomialEquiv p q h).apply_symm_apply x_max)
            obtain ⟨ε, hcoeff_eq⟩ := coeff_max_tableau_sum_eq_unit_mul c.support c x_max hx_max_s
              fun x hx _ ↦ hx_max_eq ▸
                Finset.le_max' (c.support.image (stdTableauOf p q h)) (stdTableauOf p q h x)
                  (Finset.mem_image_of_mem _ hx)
            have hcoeff_ne : (deltaPoly R hp hq * g).coeff
                (doubleTableauEquivMonomial p q h (stdTableauOf p q h x_max)) ≠ 0 := by
              rw [← hsum]; change (∑ x ∈ c.support, c x • evalStdMinorWord R p q h x).coeff _ ≠ 0
              rw [hcoeff_eq]
              have h1 : ((ε : ℤ) : R) * (((ε⁻¹ : ℤˣ) : ℤ) : R) = 1 := by
                rw [← Int.cast_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Int.cast_one]
              refine mul_ne_zero (Finsupp.mem_support_iff.mp hx_max_s) fun hz ↦ ?_
              rw [hz, zero_mul] at h1; exact zero_ne_one h1
            obtain ⟨es', hes'⟩ := topMinorSeq_head_of_mem_support_deltaPoly_mul hh hp hq
              e_max.1 e_max.2.1 e_max.2.2 g (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
            have hsz' : ∀ E ∈ es', E.sz ≤ h :=
              fun E hE ↦ e_max.2.2 E (hes' ▸ List.mem_cons_of_mem _ hE)
            have hstd' : IsStandardElemWord es' :=
              (isStandardElemWord_cons_topMinorSeq_iff hh hp hq es' hsz').mp (hes' ▸ e_max.2.1)
            let x' : StdMinorWord p q h :=
              ⟨es'.map ArcElemSeq.norm, ⟨es', hstd', rfl⟩, fun J hJ ↦ by
                rcases List.mem_map.mp hJ with ⟨E, hE, rfl⟩; exact hsz' E hE⟩
            have hxmax_eq : x_max.1 = topMinorSeq hh hp hq :: x'.1 := by
              rw [← hmap_max, hes', List.map_cons, maxElemOfMinor_norm]
            have hq_split : evalStdMinorWord R p q h x_max =
                deltaPoly R hp hq * evalStdMinorWord R p q h x' := by
              rw [evalStdMinorWord_def, evalStdMinorWord_def, hxmax_eq, quotEvalMinorWord_cons,
                map_mul, ← deltaPoly_of_one_le R hh hp hq]
            have hcard' : (c.erase x_max).support.card ≤ k := by
              rw [Finsupp.support_erase, Finset.card_erase_of_mem hx_max_s]
              have hpos : 0 < c.support.card := Finset.card_pos.mpr ⟨x_max, hx_max_s⟩; omega
            have hsum' : (c.erase x_max).sum (fun x r ↦ r • evalStdMinorWord R p q h x) =
                deltaPoly R hp hq * (g - c x_max • evalStdMinorWord R p q h x') := by
              have hsum_add : c.sum (fun x r ↦ r • evalStdMinorWord R p q h x) =
                  c x_max • evalStdMinorWord R p q h x_max +
                    (c.erase x_max).sum (fun x r ↦ r • evalStdMinorWord R p q h x) := by
                conv_lhs => rw [← Finsupp.single_add_erase x_max c]
                rw [Finsupp.sum_add_index' (h := fun x r ↦ r • evalStdMinorWord R p q h x)
                  (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _),
                  Finsupp.sum_single_index (h := fun x r ↦ r • evalStdMinorWord R p q h x)
                    (zero_smul _ _)]
              rw [hsum_add, hq_split] at hsum
              rw [mul_sub, ← hsum, ← mul_smul_comm, add_sub_cancel_left]
            simpa [sub_add_cancel] using Submodule.add_mem _
              (ih (g - c x_max • evalStdMinorWord R p q h x') (c.erase x_max) hcard' hsum')
              (Submodule.smul_mem _ (c x_max) (Submodule.subset_span ⟨x', rfl⟩))
          · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne_supp
            rw [hne_supp, Finsupp.sum_zero_index] at hsum
            rw [(mul_eq_zero.mp hsum.symm).resolve_left (deltaPoly_ne_zero R hp hq)]
            exact Submodule.zero_mem _
      exact hcard_ind c.support.card g c le_rfl hc
    · have hh0 : h = 0 := by omega
      subst hh0; rw [deltaPoly_zero, one_mul] at hg; exact hg
  induction n with
  | zero => simpa using hmem
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hmem
    exact ih (hstep _ hmem)

end Papers.arxiv_2108_06864
