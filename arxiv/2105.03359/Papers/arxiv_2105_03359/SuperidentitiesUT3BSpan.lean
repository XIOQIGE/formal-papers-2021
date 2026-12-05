module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03359.SuperidentitiesUT3BRed

import Papers.arxiv_2105_03359.TriangularBasisSpan

/-!
# Grading $(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$ on $UT_3$: Spanning Modulo $Q$

This module defines the candidate basis `ut3BBasisSet F` of
$F\langle Y \cup Z\rangle / \mathrm{Id}(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$ and proves that
its image spans the quotient $F\langle Y \cup Z\rangle / Q$ over any finite field $F$, under
standard Lean axioms:

1. **Candidate basis sets**: `ut3BBasisSetA`, `ut3BBasisSetB`, `ut3BBasisSet`,
   `ut3BBasisSetA_eq_image_embedY`, and `pad_to_ut3BBasisSetB`.
2. **Quotient spanning modulo $Q$**: `span_ut3BBasisSet_mod_idealQ_eq_top`.

## Main declarations

- `Papers.arxiv_2105_03359.ut3BBasisSetA`
- `Papers.arxiv_2105_03359.ut3BBasisSetB`
- `Papers.arxiv_2105_03359.ut3BBasisSet`
- `Papers.arxiv_2105_03359.ut3BBasisSetA_eq_image_embedY`
- `Papers.arxiv_2105_03359.pad_to_ut3BBasisSetB`
- `Papers.arxiv_2105_03359.span_ut3BBasisSet_mod_idealQ_eq_top`

## Source correspondence

- Section 4 (`Superidentities of UT_3 with the grading (B^(0), B^(1))`, lines 782–821 of
  `artigoversaofinalarkiv.tex`): Proposition 4.5 `\label{generators module Q}`.

## Formalization Notes

- Uses the repaired $Z$-degree-$1$ and $Z$-degree-$2$ commutator reductions modulo $N$ from
  `Papers.arxiv_2105_03359.SuperidentitiesUT3B` and
  `Papers.arxiv_2105_03359.SuperidentitiesUT3BRed`.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### Candidate basis and spanning of $F\langle Y \cup Z\rangle / Q$ -/

section SpanningModQ

/-- Even-variable basis elements $y_0^{r_0} \cdots y_{m-1}^{r_{m-1}} p^\theta$ of
$F\langle Y \cup Z\rangle / Q$ with $0 \le r_i < |F|$, `IsOrderedQCommutator F p`,
$\theta \in \{0, 1\}$, and $\sum r_i + \theta \ge 1$. -/
def ut3BBasisSetA (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  {f | ∃ (r : List ℕ) (p : NonUnitalFreeAlgebra F ℕ) (θ : ℕ),
    (∀ e ∈ r, e < Fintype.card F) ∧ IsOrderedQCommutator F p ∧ (θ = 0 ∨ θ = 1) ∧
    1 ≤ r.sum + θ ∧ f = fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor (embedY F p) θ)}

/-- Definitional formula for `ut3BBasisSetA`. -/
theorem ut3BBasisSetA_def (F : Type*) [Field F] [Fintype F] :
    ut3BBasisSetA F =
      {f | ∃ (r : List ℕ) (p : NonUnitalFreeAlgebra F ℕ) (θ : ℕ),
        (∀ e ∈ r, e < Fintype.card F) ∧ IsOrderedQCommutator F p ∧ (θ = 0 ∨ θ = 1) ∧
        1 ≤ r.sum + θ ∧
        f = fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor (embedY F p) θ)} := rfl

/-- $Z$-containing basis elements
$y_0^{r_0} \cdots y_{m-1}^{r_{m-1}} [z_j, y_0^{(s_0)}, \ldots, y_{m-1}^{(s_{m-1})}]
[z_k, y_0^{(t_0)}, \ldots, y_{m-1}^{(t_{m-1})}]^\mu$ of $F\langle Y \cup Z\rangle / Q$ with
$m \ge 1$, $0 \le r_i, s_i, t_i < |F|$, and $\mu \in \{0, 1\}$. -/
def ut3BBasisSetB (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  {f | ∃ (m j k : ℕ) (r ss ts : List ℕ) (μ : ℕ),
    1 ≤ m ∧ r.length = m ∧ ss.length = m ∧ ts.length = m ∧
    (∀ e ∈ r, e < Fintype.card F) ∧ (∀ s ∈ ss, s < Fintype.card F) ∧
    (∀ t ∈ ts, t < Fintype.card F) ∧ (μ = 0 ∨ μ = 1) ∧
    f = fromFreeAlgebra
      (yPrefixPoly F SuperVar.y r *
        (toFreeAlgebra (zYIterComm F j ((List.range m).zip ss)) *
          optFactor (zYIterComm F k ((List.range m).zip ts)) μ))}

/-- Definitional formula for `ut3BBasisSetB`. -/
theorem ut3BBasisSetB_def (F : Type*) [Field F] [Fintype F] :
    ut3BBasisSetB F =
      {f | ∃ (m j k : ℕ) (r ss ts : List ℕ) (μ : ℕ),
        1 ≤ m ∧ r.length = m ∧ ss.length = m ∧ ts.length = m ∧
        (∀ e ∈ r, e < Fintype.card F) ∧ (∀ s ∈ ss, s < Fintype.card F) ∧
        (∀ t ∈ ts, t < Fintype.card F) ∧ (μ = 0 ∨ μ = 1) ∧
        f = fromFreeAlgebra
          (yPrefixPoly F SuperVar.y r *
            (toFreeAlgebra (zYIterComm F j ((List.range m).zip ss)) *
              optFactor (zYIterComm F k ((List.range m).zip ts)) μ))} := rfl

/-- Candidate linear basis set of $F\langle Y \cup Z\rangle / Q$ and
$F\langle Y \cup Z\rangle / \mathrm{Id}(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$. -/
def ut3BBasisSet (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  ut3BBasisSetA F ∪ ut3BBasisSetB F

/-- Definitional formula for `ut3BBasisSet`. -/
theorem ut3BBasisSet_def (F : Type*) [Field F] [Fintype F] :
    ut3BBasisSet F = ut3BBasisSetA F ∪ ut3BBasisSetB F := rfl

/-- `ut3BBasisSetA F` is the exact image of `ut2OrdinaryBasisSet F` under `embedY F`. -/
theorem ut3BBasisSetA_eq_image_embedY (F : Type*) [Field F] [Fintype F] :
    ut3BBasisSetA F = embedY F '' ut2OrdinaryBasisSet F := by
  let φ : FreeAlgebra F ℕ →ₐ[F] FreeAlgebra F SuperVar :=
    FreeAlgebra.lift F (FreeAlgebra.ι F ∘ SuperVar.y)
  have hcomm_apply : ∀ x : NonUnitalFreeAlgebra F ℕ,
      toFreeAlgebra (embedY F x) = φ (toFreeAlgebra x) := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single w r =>
      have hsm : MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : F) := by
        simp [MonoidAlgebra.smul_single]
      rw [hsm, map_smul, map_smul, map_smul, map_smul]; clear hsm
      congr 1
      induction w using FreeSemigroup.recOnMul with
      | ih1 i =>
        change toFreeAlgebra (embedY F (NonUnitalFreeAlgebra.of i)) =
          φ (toFreeAlgebra (NonUnitalFreeAlgebra.of i))
        simp [embedY_of, toFreeAlgebra_of, φ, FreeAlgebra.lift_ι_apply]
      | ih2 i u _ ih =>
        have hmul : MonoidAlgebra.single (FreeSemigroup.of i * u) (1 : F) =
            NonUnitalFreeAlgebra.of i * MonoidAlgebra.single u 1 := by
          simp [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single]
        rw [hmul, map_mul, map_mul, map_mul, map_mul, ih]
        simp [embedY_of, toFreeAlgebra_of, φ, FreeAlgebra.lift_ι_apply]
  have hlift : ∀ (r : List ℕ) (p : NonUnitalFreeAlgebra F ℕ) (θ : ℕ), 1 ≤ r.sum + θ →
      embedY F (fromFreeAlgebra (yPrefixPoly F id r * optFactor p θ)) =
        fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor (embedY F p) θ) := by
    intro r p θ hpos
    apply toFreeAlgebra_injective
    have hw1 : FreeAlgebra.wordCoeff (yPrefixPoly F id r * optFactor p θ) 1 = 0 :=
      wordCoeff_one_eq_zero_of_sum_pos id r p θ hpos
    have hw2 : FreeAlgebra.wordCoeff (yPrefixPoly F SuperVar.y r * optFactor (embedY F p) θ) 1 =
        0 := wordCoeff_one_eq_zero_of_sum_pos SuperVar.y r (embedY F p) θ hpos
    rw [toFreeAlgebra_fromFreeAlgebra hw2, hcomm_apply, toFreeAlgebra_fromFreeAlgebra hw1, map_mul]
    congr 1
    · rw [yPrefixPoly_def, yPrefixPoly_def, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun ⟨e, i⟩ _ ↦ ?_
      simp [φ, FreeAlgebra.lift_ι_apply]
    · rw [optFactor_def, optFactor_def, map_pow, hcomm_apply]
  ext f
  rw [ut3BBasisSetA_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, p, θ, hr, hp, hθ, hpos, rfl⟩
    exact ⟨fromFreeAlgebra (yPrefixPoly F id r * optFactor p θ),
      (ut2OrdinaryBasisSet_def F ▸ ⟨r, p, θ, hr, hp, hθ, hpos, rfl⟩), hlift r p θ hpos⟩
  · rintro ⟨g, hg, rfl⟩
    rw [ut2OrdinaryBasisSet_def] at hg
    obtain ⟨r, p, θ, hr, hp, hθ, hpos, rfl⟩ := hg
    exact ⟨r, p, θ, hr, hp, hθ, hpos, hlift r p θ hpos⟩

/-- Padding any lists `r, ss, ts` of exponents `< |F|` to a common length `m ≥ 1` yields an element
of `ut3BBasisSetB F`. -/
theorem pad_to_ut3BBasisSetB {F : Type*} [Field F] [Fintype F]
    {r ss ts : List ℕ} (j k μ : ℕ)
    (hr : ∀ e ∈ r, e < Fintype.card F) (hss : ∀ s ∈ ss, s < Fintype.card F)
    (hts : ∀ t ∈ ts, t < Fintype.card F) (hμ : μ = 0 ∨ μ = 1) :
    fromFreeAlgebra
        (yPrefixPoly F SuperVar.y r *
          (toFreeAlgebra (zYIterComm F j ((List.range ss.length).zip ss)) *
            optFactor (zYIterComm F k ((List.range ts.length).zip ts)) μ)) ∈
      ut3BBasisSetB F := by
  have hy_pad : ∀ (l : List ℕ) (n : ℕ),
      yPrefixPoly F SuperVar.y (l ++ List.replicate n 0) = yPrefixPoly F SuperVar.y l := by
    have hsnoc : ∀ (l : List ℕ) (e : ℕ),
        yPrefixPoly F SuperVar.y (l ++ [e]) =
          yPrefixPoly F SuperVar.y l * FreeAlgebra.ι F (.y l.length) ^ e := fun l e ↦ by
      rw [yPrefixPoly_def, yPrefixPoly_def, List.zipIdx_append, List.map_append, List.prod_append]
      simp
    intro l n; induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ', ← List.append_assoc, hsnoc, pow_zero, mul_one, ih]
  have hz_pad : ∀ (idx : ℕ) (l : List ℕ) (n : ℕ),
      zYIterComm F idx ((List.range (l.length + n)).zip (l ++ List.replicate n 0)) =
        zYIterComm F idx ((List.range l.length).zip l) := by
    intro idx l n; induction n with
    | zero => simp
    | succ n ih =>
      have hrng : List.range (l.length + (n + 1)) =
          List.range (l.length + n) ++ [l.length + n] := List.range_succ
      have hrep : l ++ List.replicate (n + 1) 0 = (l ++ List.replicate n 0) ++ [0] := by
        rw [List.replicate_succ', List.append_assoc]
      have hlen : (List.range (l.length + n)).length = (l ++ List.replicate n 0).length := by simp
      rw [hrng, hrep, List.zip_append hlen, List.zip_cons_cons, List.zip_nil_right,
        zYIterComm_snoc, iterCommutator_zero, ih]
  let m := max 1 (max r.length (max ss.length ts.length))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hrm : r.length ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hsm : ss.length ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have htm : ts.length ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let r' := r ++ List.replicate (m - r.length) 0
  let ss' := ss ++ List.replicate (m - ss.length) 0
  let ts' := ts ++ List.replicate (m - ts.length) 0
  have hpad_lt : ∀ {l : List ℕ} (hl : ∀ e ∈ l, e < Fintype.card F) (n : ℕ),
      ∀ e ∈ l ++ List.replicate n 0, e < Fintype.card F := fun hl n e he ↦
    (List.mem_append.mp he).elim (hl e) fun h ↦
      List.eq_of_mem_replicate h ▸ Fintype.card_pos (α := F)
  rw [ut3BBasisSetB_def]
  refine ⟨m, j, k, r', ss', ts', μ, hm1, by simp [r']; omega, by simp [ss']; omega,
    by simp [ts']; omega, hpad_lt hr _, hpad_lt hss _, hpad_lt hts _, hμ, ?_⟩
  rw [hy_pad]
  have hs_eq : m = ss.length + (m - ss.length) := by omega
  have ht_eq : m = ts.length + (m - ts.length) := by omega
  conv_rhs => rw [hs_eq]
  rw [hz_pad]
  have hts_eq : zYIterComm F k ((List.range (ss.length + (m - ss.length))).zip ts') =
      zYIterComm F k ((List.range ts.length).zip ts) := by
    rw [← hs_eq, ht_eq, hz_pad]
  rw [hts_eq]

private noncomputable def spanZ1 (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  Submodule.span F {u | ∃ (j : ℕ) (ss : List ℕ),
    (∀ s ∈ ss, s < Fintype.card F) ∧ u = zYIterComm F j ((List.range ss.length).zip ss)}

private noncomputable def spanZ2 (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  Submodule.span F {u | ∃ (j k : ℕ) (ss ts : List ℕ),
    (∀ s ∈ ss, s < Fintype.card F) ∧ (∀ t ∈ ts, t < Fintype.card F) ∧
    u = zYIterComm F j ((List.range ss.length).zip ss) *
      zYIterComm F k ((List.range ts.length).zip ts)}

private noncomputable def spanCEven (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  Submodule.span F {u | ∃ p : NonUnitalFreeAlgebra F ℕ,
    IsOrderedQCommutator F p ∧ u = embedY F p}

private theorem spanZ1_le_odd (F : Type*) [Field F] [Fintype F] :
    spanZ1 F ≤ freeSuperGrading F 1 :=
  Submodule.span_le.mpr fun _ ⟨j, _, _, h⟩ ↦ h ▸ zYIterComm_mem_freeSuperGrading_one F j _

private theorem spanZ1_mul_spanZ1 {F : Type*} [Field F] [Fintype F]
    {u v : NonUnitalFreeAlgebra F SuperVar} (hu : u ∈ spanZ1 F) (hv : v ∈ spanZ1 F) :
    u * v ∈ spanZ2 F := by
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨j, ss, hss, rfl⟩ := ha
    induction hv using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add c d _ _ hc hd => rw [mul_add]; exact add_mem hc hd
    | smul r c _ hc => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hc
    | mem b hb =>
      obtain ⟨k, ts, hts, rfl⟩ := hb
      exact Submodule.subset_span ⟨j, k, ss, ts, hss, hts, rfl⟩

private theorem of_z_mem_spanZ1 (F : Type*) [Field F] [Fintype F] (j : ℕ) :
    NonUnitalFreeAlgebra.of (.z j) ∈ spanZ1 F :=
  Submodule.subset_span ⟨j, [], by simp, rfl⟩

private noncomputable def filterZDegOneSpan (F : Type*) [CommRing F] :
    NonUnitalFreeAlgebra F SuperVar →ₗ[F] NonUnitalFreeAlgebra F SuperVar :=
  (MonoidAlgebra.coeffLinearEquiv F).symm.toLinearMap.comp
    ((Finsupp.llift (FreeSemigroup SuperVar →₀ F) F F (FreeSemigroup SuperVar)
      fun w : FreeSemigroup SuperVar ↦
        if zDegSemigroup w = 1 then Finsupp.single w (1 : F) else 0).comp
      (MonoidAlgebra.coeffLinearEquiv F).toLinearMap)

private theorem filterZDegOneSpan_hom {F : Type*} [CommRing F]
    {f : NonUnitalFreeAlgebra F SuperVar} {d : ℕ}
    (hf : ∀ w, f.coeff w ≠ 0 → zDegSemigroup w = d) :
    filterZDegOneSpan F f = if d = 1 then f else 0 := by
  have hsingle : ∀ (w : FreeSemigroup SuperVar) (r : F),
      filterZDegOneSpan F (MonoidAlgebra.single w r) =
        if zDegSemigroup w = 1 then MonoidAlgebra.single w r else 0 := fun w r ↦ by
    have hs : (MonoidAlgebra.coeffLinearEquiv F) (MonoidAlgebra.single w r) =
        Finsupp.single w r := by ext x; simp [MonoidAlgebra.coeff_single]
    rw [filterZDegOneSpan, LinearMap.comp_apply,
      LinearMap.comp_apply (g := (MonoidAlgebra.coeffLinearEquiv F).toLinearMap),
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_coe, hs, Finsupp.llift_apply,
      Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]
    split_ifs <;> simp [Finsupp.smul_single]
  have hsum : f = ∑ w ∈ f.coeff.support, MonoidAlgebra.single w (f.coeff w) := by
    ext x; rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hx : x ∈ f.coeff.support
    · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [MonoidAlgebra.coeff_single, hyx])
        (fun h ↦ absurd hx h)]; simp
    · rw [Finset.sum_eq_zero fun y hy ↦ by
        have hyx : y ≠ x := fun h ↦ hx (h ▸ hy); simp [MonoidAlgebra.coeff_single, hyx]]
      exact Finsupp.notMem_support_iff.mp hx
  conv_lhs => rw [hsum]
  rw [map_sum]
  split_ifs with hd
  · subst hd; conv_rhs => rw [hsum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [hsingle, ite_eq_left (hf w (Finsupp.mem_support_iff.mp hw))]
  · refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [hsingle, ite_eq_right (by rw [hf w (Finsupp.mem_support_iff.mp hw)]; exact hd)]

private theorem exists_varCommList_of_orderedSpan {F : Type*} [CommRing F] :
    ∀ cs : List (NonUnitalFreeAlgebra F SuperVar), (∀ c ∈ cs, IsOrderedVarCommutator F c) →
      ∃ ls : List (List SuperVar),
        ls.length = cs.length ∧ (∀ l ∈ ls, 2 ≤ l.length) ∧ ls.map (varCommutator F) = cs
  | [], _ => ⟨[], rfl, by simp, rfl⟩
  | c :: rest, hcs => by
    obtain ⟨l, hl, rfl⟩ := (hcs c List.mem_cons_self).isVarCommutator
    obtain ⟨ls', hlen', h2', hmap'⟩ :=
      exists_varCommList_of_orderedSpan rest (fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx))
    exact ⟨l :: ls', by simp [hlen'], fun x hx ↦ (List.mem_cons.mp hx).elim
      (fun h ↦ h ▸ hl) (h2' x), by simp [hmap']⟩

private theorem varCommutator_zDeg_one_mem_spanZ1_sup_idealQ {F : Type*} [Field F] [Fintype F]
    {l : List SuperVar} (hl : 2 ≤ l.length) (hcnt : l.countP SuperVar.isZ = 1) :
    varCommutator F l ∈ spanZ1 F ⊔ idealQ F := by
  obtain ⟨u, hu_mem, huz⟩ := List.countP_pos_iff.mp (by omega : 0 < l.countP SuperVar.isZ)
  have hzu : ∃ j : ℕ, u = .z j := by cases u with | y _ => simp at huz | z j => exact ⟨j, rfl⟩
  obtain ⟨j, rfl⟩ := hzu
  obtain ⟨α, m, ss, g, _, _, hss_len, hss_lt, hg_span, hg_deg, hmodN⟩ :=
    varCommutator_zDeg_one_mod_idealN (F := F) hl j hcnt hu_mem
  have hg_Q : g ∈ idealQ F := by
    have hfg : filterZDegOneSpan F g = g := by simpa using filterZDegOneSpan_hom hg_deg
    rw [← hfg]; clear hg_deg hmodN hfg
    induction hg_span using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact (idealQ F).add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact (idealQ F).smul_mem r ha
    | mem q hq =>
      obtain ⟨cs, hlen, hcs, rfl⟩ := hq
      obtain ⟨ls, hls_len, hls_2, hls_map⟩ := exists_varCommList_of_orderedSpan cs hcs
      rw [← hls_map, filterZDegOneSpan_hom (fun _ hw ↦ coeff_neProd_varComm_zDeg ls hw)]
      split_ifs with h1
      · rcases ls with _ | ⟨l₁, _ | ⟨l₂, tl⟩⟩
        · simp [← hls_len] at hlen
        · simp [← hls_len] at hlen
        · have h12_Q : varCommutator F l₁ * varCommutator F l₂ ∈ idealQ F := by
            by_contra hnot
            obtain ⟨c1, c2⟩ := zDeg_of_varCommutator_list_mul_notMem_idealQ
              (hls_2 l₁ List.mem_cons_self)
              (hls_2 l₂ (List.mem_cons_of_mem _ List.mem_cons_self)) hnot
            simp only [List.flatten_cons, List.countP_append, c1, c2] at h1; omega
          cases tl with
          | nil => simpa [neProd_cons_cons] using h12_Q
          | cons l₃ tl' =>
            have hsplit : (l₁ :: l₂ :: l₃ :: tl').map (varCommutator F) =
                [varCommutator F l₁, varCommutator F l₂] ++
                  (l₃ :: tl').map (varCommutator F) := rfl
            rw [hsplit, neProd_append_of_ne_nil (by simp) (by simp), neProd_cons_cons,
              neProd_singleton]
            exact (isT2Ideal_idealQ F).2.1 _ h12_Q _
      · exact (idealQ F).zero_mem
  have hzy_Z1 : α • zYIterComm F j ((List.range m).zip ss) ∈ spanZ1 F :=
    Submodule.smul_mem _ α (Submodule.subset_span ⟨j, ss, hss_lt, by rw [hss_len]⟩)
  have hdiff_Q : varCommutator F l - α • zYIterComm F j ((List.range m).zip ss) ∈ idealQ F := by
    have h := (idealQ F).add_mem (idealN_le_idealQ F hmodN) hg_Q
    convert h using 1; abel
  have htot := add_mem (Submodule.mem_sup_left hzy_Z1) (Submodule.mem_sup_right hdiff_Q)
  have heq : α • zYIterComm F j ((List.range m).zip ss) +
      (varCommutator F l - α • zYIterComm F j ((List.range m).zip ss)) =
      varCommutator F l := by abel
  rwa [heq] at htot

private theorem neProd_varCommutator_mem_mod_idealQ {F : Type*} [Field F] [Fintype F]
    {ps : List (NonUnitalFreeAlgebra F SuperVar)} (hps : ps ≠ [])
    (hcs : ∀ p ∈ ps, IsVarCommutator F p) :
    neProd ps ∈ spanCEven F ⊔ spanZ1 F ⊔ spanZ2 F ⊔ idealQ F := by
  have hprod_two : ∀ {c₁ c₂ : NonUnitalFreeAlgebra F SuperVar},
      IsVarCommutator F c₁ → IsVarCommutator F c₂ → c₁ * c₂ ∈ spanZ2 F ⊔ idealQ F := by
    intro c₁ c₂ hc₁ hc₂
    by_cases hQ : c₁ * c₂ ∈ idealQ F
    · exact Submodule.mem_sup_right hQ
    · obtain ⟨l₁, hl₁, rfl⟩ := hc₁
      obtain ⟨l₂, hl₂, rfl⟩ := hc₂
      obtain ⟨h1, h2⟩ := zDeg_of_varCommutator_list_mul_notMem_idealQ hl₁ hl₂ hQ
      obtain ⟨u₁, hu₁, q₁, hq₁, heq₁⟩ := Submodule.mem_sup.mp
        (varCommutator_zDeg_one_mem_spanZ1_sup_idealQ (F := F) hl₁ h1)
      obtain ⟨u₂, hu₂, q₂, hq₂, heq₂⟩ := Submodule.mem_sup.mp
        (varCommutator_zDeg_one_mem_spanZ1_sup_idealQ (F := F) hl₂ h2)
      rw [← heq₁, ← heq₂, add_mul, mul_add, mul_add]
      exact add_mem
        (add_mem (Submodule.mem_sup_left (spanZ1_mul_spanZ1 hu₁ hu₂))
          (Submodule.mem_sup_right ((isT2Ideal_idealQ F).1 _ _ hq₂)))
        (add_mem (Submodule.mem_sup_right ((isT2Ideal_idealQ F).2.1 _ hq₁ _))
          (Submodule.mem_sup_right ((isT2Ideal_idealQ F).2.1 _ hq₁ _)))
  rcases ps with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, rest⟩⟩⟩
  · contradiction
  · simp only [neProd_singleton]
    obtain ⟨l, hl, rfl⟩ := hcs p₁ List.mem_cons_self
    rcases lt_or_ge (l.countP SuperVar.isZ) 3 with hlt3 | hge3
    · interval_cases hcnt : l.countP SuperVar.isZ
      · have hmap : ∀ (xs : List SuperVar),
            xs.countP SuperVar.isZ = 0 → ∃ ys : List ℕ, xs = ys.map SuperVar.y := by
          intro xs; induction xs with
          | nil => intro _; exact ⟨[], rfl⟩
          | cons x xs' ih =>
            intro h0
            cases x with
            | y i =>
              simp only [List.countP_cons, SuperVar.isZ_y, Bool.false_eq_true, ↓reduceIte,
                Nat.add_zero] at h0
              obtain ⟨ys, rfl⟩ := ih h0; exact ⟨i :: ys, rfl⟩
            | z _ => simp at h0
        obtain ⟨ys, rfl⟩ := hmap l hcnt
        have hys_vc : IsVarCommutator F (varCommutator F ys) := ⟨ys, by simpa using hl, rfl⟩
        obtain ⟨u, hu, v, hv, huv⟩ :=
          Submodule.mem_sup.mp (isVarCommutator_mem_properQComm_sup_lieTIdealOmega hys_vc)
        have hrename : varCommutator F (ys.map SuperVar.y) = embedY F u + embedY F v := by
          rw [← map_add, huv, embedY_def, rename_varCommutator]
        rw [hrename]; clear huv hrename
        have hu_mem : embedY F u ∈ spanCEven F := by
          induction hu using Submodule.span_induction with
          | zero => simp
          | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
          | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
          | mem p hp => exact Submodule.subset_span ⟨p, hp.isOrderedQCommutator, rfl⟩
        exact add_mem
          (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hu_mem)))
          (Submodule.mem_sup_right (idealM_le_idealQ F
            (embedY_mem_idealM_of_mem_tIdealSpanNU (lieTIdealOmega_le_tIdealSpanNU F hv))))
      · obtain ⟨u, hu, q, hq, heq⟩ :=
          Submodule.mem_sup.mp (varCommutator_zDeg_one_mem_spanZ1_sup_idealQ (F := F) hl hcnt)
        rw [← heq]
        exact add_mem
          (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hu)))
          (Submodule.mem_sup_right hq)
      · obtain ⟨ab, hab, n, hn, heq1⟩ :=
          Submodule.mem_sup.mp (varCommutator_zDeg_two_mod_idealN (F := F) hl hcnt)
        obtain ⟨a, ha, b, hb, heq2⟩ := Submodule.mem_sup.mp hab
        rw [← heq1, ← heq2]; clear heq1 heq2 hab
        have ha_mem : a ∈ spanZ2 F ⊔ idealQ F := by
          induction ha using Submodule.span_induction with
          | zero => exact Submodule.zero_mem _
          | add x y _ _ hx hy => exact add_mem hx hy
          | smul r x _ hx => exact Submodule.smul_mem _ r hx
          | mem u hu =>
            obtain ⟨j, k, m, ss, hss_len, hss_lt, rfl⟩ := hu
            rw [lieBracket_def]
            have hu1 : zYIterComm F j ((List.range m).zip ss) ∈ spanZ1 F :=
              Submodule.subset_span ⟨j, ss, hss_lt, by rw [hss_len]⟩
            exact sub_mem (Submodule.mem_sup_left (spanZ1_mul_spanZ1 hu1 (of_z_mem_spanZ1 F k)))
              (Submodule.mem_sup_left (spanZ1_mul_spanZ1 (of_z_mem_spanZ1 F k) hu1))
        have hb_mem : b ∈ spanZ2 F ⊔ idealQ F := by
          induction hb using Submodule.span_induction with
          | zero => exact Submodule.zero_mem _
          | add x y _ _ hx hy => exact add_mem hx hy
          | smul r x _ hx => exact Submodule.smul_mem _ r hx
          | mem q hq =>
            obtain ⟨cs, hcs_len, hcs', _, rfl⟩ := hq
            rcases cs with _ | ⟨c₁, _ | ⟨c₂, tl⟩⟩
            · simp at hcs_len
            · simp at hcs_len
            · cases tl with
              | nil =>
                simpa [neProd_cons_cons] using hprod_two (hcs' c₁ List.mem_cons_self)
                  (hcs' c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
              | cons c₃ tl' =>
                have h123 : c₁ * c₂ * c₃ ∈ idealQ F :=
                  varCommutator_mul_mul_mem_idealQ (hcs' c₁ List.mem_cons_self)
                    (hcs' c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
                    (hcs' c₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                cases tl' with
                | nil => simpa [neProd_cons_cons, mul_assoc] using Submodule.mem_sup_right h123
                | cons c₄ tl'' =>
                  have hsplit : c₁ :: c₂ :: c₃ :: c₄ :: tl'' = [c₁, c₂, c₃] ++ (c₄ :: tl'') := rfl
                  rw [hsplit, neProd_append_of_ne_nil (by simp) (by simp), neProd_cons_cons,
                    neProd_cons_cons, neProd_singleton, ← mul_assoc]
                  exact Submodule.mem_sup_right ((isT2Ideal_idealQ F).2.1 _ h123 _)
        obtain ⟨z2, hz2, q, hq, hab_eq⟩ := Submodule.mem_sup.mp (add_mem ha_mem hb_mem)
        rw [← hab_eq]
        exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right hz2))
          (Submodule.mem_sup_right hq)) (Submodule.mem_sup_right (idealN_le_idealQ F hn))
    · exact Submodule.mem_sup_right (mem_idealQ_of_zDeg_ge_three fun w hw ↦ by
        rw [zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hw]; exact hge3)
  · simp only [neProd_cons_cons, neProd_singleton]
    obtain ⟨u, hu, q, hq, heq⟩ := Submodule.mem_sup.mp
      (hprod_two (hcs p₁ List.mem_cons_self) (hcs p₂ (List.mem_cons_of_mem _ List.mem_cons_self)))
    rw [← heq]
    exact add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right hu))
      (Submodule.mem_sup_right hq)
  · have h123 : p₁ * p₂ * p₃ ∈ idealQ F :=
      varCommutator_mul_mul_mem_idealQ (hcs p₁ List.mem_cons_self)
        (hcs p₂ (List.mem_cons_of_mem _ List.mem_cons_self))
        (hcs p₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    cases rest with
    | nil => simpa [neProd_cons_cons, mul_assoc] using Submodule.mem_sup_right h123
    | cons p₄ tl =>
      have hsplit : p₁ :: p₂ :: p₃ :: p₄ :: tl = [p₁, p₂, p₃] ++ (p₄ :: tl) := rfl
      rw [hsplit, neProd_append_of_ne_nil (by simp) (by simp), neProd_cons_cons,
        neProd_cons_cons, neProd_singleton, ← mul_assoc]
      exact Submodule.mem_sup_right ((isT2Ideal_idealQ F).2.1 _ h123 _)

private theorem embedY_mem_span_ut3BBasisSetA_sup_idealQ {F : Type*} [Field F] [Fintype F]
    (g : NonUnitalFreeAlgebra F ℕ) :
    embedY F g ∈ Submodule.span F (ut3BBasisSetA F) ⊔ idealQ F := by
  have htop : g ∈ Submodule.span F (ut2OrdinaryBasisSet F) ⊔ tIdealSpanNU F (ut2OrdinaryGen F) := by
    rw [span_ut2OrdinaryBasisSet_sup_tIdealSpanNU_eq_top]; trivial
  obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.mp htop
  clear htop
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right (idealM_le_idealQ F (embedY_mem_idealM_of_mem_tIdealSpanNU ht)))
  rw [ut3BBasisSetA_eq_image_embedY]
  induction hb using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩

private theorem ut3BBasisSetA_mul_Z12_mem {F : Type*} [Field F] [Fintype F]
    {a u : NonUnitalFreeAlgebra F SuperVar} (ha : a ∈ ut3BBasisSetA F)
    (hu : u ∈ spanZ1 F ⊔ spanZ2 F) :
    a * u ∈ Submodule.span F (ut3BBasisSet F) ⊔ idealQ F := by
  rw [ut3BBasisSetA_def] at ha
  obtain ⟨r, p, θ, hr, hp, hθ, hpos, rfl⟩ := ha
  have hw_a : FreeAlgebra.wordCoeff (yPrefixPoly F SuperVar.y r * optFactor (embedY F p) θ) 1 =
      0 := wordCoeff_one_eq_zero_of_sum_pos SuperVar.y r (embedY F p) θ hpos
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hu
  clear hu
  rcases hθ with rfl | rfl
  · simp only [optFactor_zero, mul_one] at hw_a ⊢
    rw [mul_add]; refine add_mem ?_ ?_
    · induction hw₁ using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
      | mem x hx =>
        obtain ⟨j, ss, hss, rfl⟩ := hx
        let z0 := zYIterComm F 0 ((List.range 0).zip ([] : List ℕ))
        have heq : fromFreeAlgebra (yPrefixPoly F SuperVar.y r) *
            zYIterComm F j ((List.range ss.length).zip ss) =
            fromFreeAlgebra (yPrefixPoly F SuperVar.y r *
              (toFreeAlgebra (zYIterComm F j ((List.range ss.length).zip ss)) *
                optFactor z0 0)) := by
          apply toFreeAlgebra_injective
          have hw1 : FreeAlgebra.wordCoeff
              (yPrefixPoly F SuperVar.y r *
                (toFreeAlgebra (zYIterComm F j ((List.range ss.length).zip ss)) * 1)) 1 = 0 := by
            rw [mul_one, wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, mul_zero]
          rw [map_mul, toFreeAlgebra_fromFreeAlgebra hw_a, optFactor_zero,
            toFreeAlgebra_fromFreeAlgebra hw1, mul_one]
        rw [heq]
        have hmemB := pad_to_ut3BBasisSetB (F := F) (r := r) (ss := ss) (ts := [])
          j 0 0 hr hss (by simp) (Or.inl rfl)
        exact Submodule.mem_sup_left (Submodule.subset_span (ut3BBasisSet_def F ▸ Or.inr hmemB))
    · induction hw₂ using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
      | mem x hx =>
        obtain ⟨j, k, ss, ts, hss, hts, rfl⟩ := hx
        have heq : fromFreeAlgebra (yPrefixPoly F SuperVar.y r) *
            (zYIterComm F j ((List.range ss.length).zip ss) *
              zYIterComm F k ((List.range ts.length).zip ts)) =
            fromFreeAlgebra (yPrefixPoly F SuperVar.y r *
              (toFreeAlgebra (zYIterComm F j ((List.range ss.length).zip ss)) *
                optFactor (zYIterComm F k ((List.range ts.length).zip ts)) 1)) := by
          apply toFreeAlgebra_injective
          have hw2 : FreeAlgebra.wordCoeff
              (yPrefixPoly F SuperVar.y r *
                (toFreeAlgebra (zYIterComm F j ((List.range ss.length).zip ss)) *
                  toFreeAlgebra (zYIterComm F k ((List.range ts.length).zip ts)))) 1 = 0 := by
            rw [wordCoeff_mul_one, wordCoeff_mul_one, wordCoeff_toFreeAlgebra_one, zero_mul,
              mul_zero]
          rw [map_mul, map_mul, toFreeAlgebra_fromFreeAlgebra hw_a, optFactor_one,
            toFreeAlgebra_fromFreeAlgebra hw2]
        rw [heq]
        have hmemB := pad_to_ut3BBasisSetB (F := F) (r := r) (ss := ss) (ts := ts)
          j k 1 hr hss hts (Or.inr rfl)
        exact Submodule.mem_sup_left (Submodule.subset_span (ut3BBasisSet_def F ▸ Or.inr hmemB))
  · refine Submodule.mem_sup_right ?_
    have hp_mul : embedY F p * (w₁ + w₂) ∈ idealQ F := by
      rw [mul_add]; refine (idealQ F).add_mem ?_ ?_
      · exact idealM_le_idealQ F (hp.embedY_mul_mem_idealM (spanZ1_le_odd F hw₁))
      · induction hw₂ using Submodule.span_induction with
        | zero => simp
        | add x y _ _ hx hy => rw [mul_add]; exact (idealQ F).add_mem hx hy
        | smul c x _ hx => rw [mul_smul_comm]; exact (idealQ F).smul_mem c hx
        | mem x hx =>
          obtain ⟨j, k, ss, ts, _, _, rfl⟩ := hx
          rw [← mul_assoc]
          exact (isT2Ideal_idealQ F).2.1 _
            (idealM_le_idealQ F (hp.embedY_mul_mem_idealM
              (zYIterComm_mem_freeSuperGrading_one F j _))) _
    rcases Nat.eq_zero_or_pos r.sum with hr0 | hr_pos
    · have hpref1 : yPrefixPoly F SuperVar.y r = 1 := by
        rw [yPrefixPoly_def]
        have h0 : ∀ e ∈ r, e = 0 := fun e he ↦ by have := List.le_sum_of_mem he; omega
        refine List.prod_eq_one fun x hx ↦ ?_
        obtain ⟨⟨e, i⟩, hei, rfl⟩ := List.mem_map.mp hx
        have he_mem : e ∈ r := by
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hei
          have hidx' : idx < r.length := by simpa using hidx
          have := congrArg Prod.fst hget
          simp only [List.getElem_zipIdx] at this; rw [← this]; exact List.getElem_mem hidx'
        dsimp only
        rw [h0 e he_mem, pow_zero]
      rw [hpref1, one_mul, optFactor_one, fromFreeAlgebra_toFreeAlgebra]
      exact hp_mul
    · have hwr : FreeAlgebra.wordCoeff (yPrefixPoly F SuperVar.y r) 1 = 0 := by
        simpa using wordCoeff_one_eq_zero_of_sum_pos SuperVar.y r
          (0 : NonUnitalFreeAlgebra F SuperVar) 0 (by omega)
      have hsplit_a : fromFreeAlgebra (yPrefixPoly F SuperVar.y r * optFactor (embedY F p) 1) =
          fromFreeAlgebra (yPrefixPoly F SuperVar.y r) * embedY F p := by
        apply toFreeAlgebra_injective
        rw [toFreeAlgebra_fromFreeAlgebra hw_a, map_mul, toFreeAlgebra_fromFreeAlgebra hwr,
          optFactor_one]
      rw [hsplit_a, mul_assoc]
      exact (isT2Ideal_idealQ F).1 _ _ hp_mul

private theorem odd_mul_odd_mul_odd_mem_idealQ {F : Type*} [Field F] [Fintype F]
    {a b c : NonUnitalFreeAlgebra F SuperVar}
    (ha : a ∈ freeSuperGrading F 1) (hb : b ∈ freeSuperGrading F 1)
    (hc : c ∈ freeSuperGrading F 1) :
    a * b * c ∈ idealQ F := by
  let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun x ↦
    match x with | .y _ => 0 | .z 0 => a | .z 1 => b | .z (_ + 2) => c
  have hσ : IsSuperValuation (freeSuperGrading F) σ :=
    ⟨fun _ ↦ zero_mem _, fun n ↦ by rcases n with _ | _ | _ <;> assumption⟩
  have hgen : NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) *
      NonUnitalFreeAlgebra.of (.z 2) ∈ idealQ F :=
    subset_t2IdealSpan _ (Or.inl rfl)
  simpa [σ] using (isT2Ideal_idealQ F).2.2 (NonUnitalFreeAlgebra.eval σ)
    (isSuperEndo_eval hσ) _ hgen

private theorem spanZ12_mul_commBlock_mem {F : Type*} [Field F] [Fintype F]
    {u v : NonUnitalFreeAlgebra F SuperVar} (hu : u ∈ spanZ1 F ⊔ spanZ2 F)
    (hv : v ∈ spanCEven F ⊔ spanZ1 F ⊔ spanZ2 F ⊔ idealQ F) :
    u * v ∈ spanZ1 F ⊔ spanZ2 F ⊔ idealQ F := by
  obtain ⟨ab, hab, q, hq, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c1, hc1, z2, hz2, rfl⟩ := Submodule.mem_sup.mp hab
  obtain ⟨ce, hce, z1, hz1, rfl⟩ := Submodule.mem_sup.mp hc1
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  clear hu hv hab hc1
  rw [mul_add]
  refine add_mem ?_ (Submodule.mem_sup_right ((isT2Ideal_idealQ F).1 _ _ hq))
  have hZ1_ce : ∀ {x y : NonUnitalFreeAlgebra F SuperVar}, x ∈ spanZ1 F → y ∈ spanCEven F →
      x * y ∈ idealQ F := fun hx hy ↦ by
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact (idealQ F).add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact (idealQ F).smul_mem r ha
    | mem a ha =>
      obtain ⟨p, hp, rfl⟩ := ha
      exact idealN_le_idealQ F (hp.odd_mul_embedY_mem_idealN (spanZ1_le_odd F hx))
  have hZ2_ce : ∀ {x y : NonUnitalFreeAlgebra F SuperVar}, x ∈ spanZ2 F → y ∈ spanCEven F →
      x * y ∈ idealQ F := fun hx hy ↦ by
    induction hx using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact (idealQ F).add_mem ha hb
    | smul r a _ ha => rw [smul_mul_assoc]; exact (idealQ F).smul_mem r ha
    | mem a ha =>
      obtain ⟨j, k, ss, ts, _, hts, rfl⟩ := ha
      rw [mul_assoc]
      exact (isT2Ideal_idealQ F).1 _ _ (hZ1_ce (Submodule.subset_span ⟨k, ts, hts, rfl⟩) hy)
  have hZ1_Z2 : ∀ {x y : NonUnitalFreeAlgebra F SuperVar}, x ∈ spanZ1 F → y ∈ spanZ2 F →
      x * y ∈ idealQ F := fun hx hy ↦ by
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact (idealQ F).add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact (idealQ F).smul_mem r ha
    | mem a ha =>
      obtain ⟨j, k, ss, ts, _, _, rfl⟩ := ha
      rw [← mul_assoc]
      exact odd_mul_odd_mul_odd_mem_idealQ (spanZ1_le_odd F hx)
        (zYIterComm_mem_freeSuperGrading_one F j _) (zYIterComm_mem_freeSuperGrading_one F k _)
  have hZ2_Z1 : ∀ {x y : NonUnitalFreeAlgebra F SuperVar}, x ∈ spanZ2 F → y ∈ spanZ1 F →
      x * y ∈ idealQ F := fun hx hy ↦ by
    induction hx using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact (idealQ F).add_mem ha hb
    | smul r a _ ha => rw [smul_mul_assoc]; exact (idealQ F).smul_mem r ha
    | mem a ha =>
      obtain ⟨j, k, ss, ts, _, _, rfl⟩ := ha
      exact odd_mul_odd_mul_odd_mem_idealQ (zYIterComm_mem_freeSuperGrading_one F j _)
        (zYIterComm_mem_freeSuperGrading_one F k _) (spanZ1_le_odd F hy)
  have hZ2_Z2 : ∀ {x y : NonUnitalFreeAlgebra F SuperVar}, x ∈ spanZ2 F → y ∈ spanZ2 F →
      x * y ∈ idealQ F := fun hx hy ↦ by
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact (idealQ F).add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact (idealQ F).smul_mem r ha
    | mem a ha =>
      obtain ⟨j, k, ss, ts, hss, _, rfl⟩ := ha
      rw [← mul_assoc]
      exact (isT2Ideal_idealQ F).2.1 _
        (hZ2_Z1 hx (Submodule.subset_span ⟨j, ss, hss, rfl⟩)) _
  rw [add_mul, mul_add, mul_add, mul_add, mul_add]
  exact add_mem
    (add_mem (add_mem (Submodule.mem_sup_right (hZ1_ce hu₁ hce))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (spanZ1_mul_spanZ1 hu₁ hz1))))
      (Submodule.mem_sup_right (hZ1_Z2 hu₁ hz2)))
    (add_mem (add_mem (Submodule.mem_sup_right (hZ2_ce hu₂ hce))
      (Submodule.mem_sup_right (hZ2_Z1 hu₂ hz1)))
      (Submodule.mem_sup_right (hZ2_Z2 hu₂ hz2)))

private theorem split_sorted_superVar_B :
    ∀ (xs : List SuperVar), xs.Pairwise (· ≤ ·) →
      ∃ (ys zs : List ℕ), ys.Pairwise (· ≤ ·) ∧ xs = ys.map SuperVar.y ++ zs.map SuperVar.z
  | [], _ => ⟨[], [], List.Pairwise.nil, rfl⟩
  | .y i :: rest, hp => by
    rw [List.pairwise_cons] at hp
    obtain ⟨ys, zs, hys, hrest⟩ := split_sorted_superVar_B rest hp.2
    refine ⟨i :: ys, zs, List.pairwise_cons.mpr ⟨fun k hk ↦ ?_, hys⟩, by simp [hrest]⟩
    exact SuperVar.y_le_y_iff.mp (hp.1 _ (hrest ▸ List.mem_append_left _ (List.mem_map_of_mem hk)))
  | .z j :: rest, hp => by
    rw [List.pairwise_cons] at hp
    have hall_z : ∀ (ms : List SuperVar), (∀ w ∈ ms, SuperVar.z j ≤ w) →
        ∃ zs' : List ℕ, ms = zs'.map SuperVar.z := by
      intro ms; induction ms with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons w tl ih =>
        intro hw; cases w with
        | y k => exact absurd (hw _ List.mem_cons_self) (SuperVar.not_z_le_y j k)
        | z k =>
          obtain ⟨zs', rfl⟩ := ih (fun u hu ↦ hw u (List.mem_cons_of_mem _ hu))
          exact ⟨k :: zs', rfl⟩
    obtain ⟨zs', rfl⟩ := hall_z rest hp.1; exact ⟨[], j :: zs', List.Pairwise.nil, rfl⟩

/-- The quotient vector space $F\langle Y \cup Z\rangle / Q$ modulo `idealQ F` is spanned over `F`
by the image of `ut3BBasisSet F`. -/
theorem span_ut3BBasisSet_mod_idealQ_eq_top (F : Type*) [Field F] [Fintype F] :
    Submodule.span F ((idealQ F).mkQ '' ut3BBasisSet F) = ⊤ := by
  let M : Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
    Submodule.span F (ut3BBasisSet F) ⊔ idealQ F
  suffices hM : M = ⊤ by
    rw [eq_top_iff]; rintro q -
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (idealQ F) q
    obtain ⟨b, hb, i, hi, rfl⟩ := Submodule.mem_sup.mp (hM.symm ▸ Submodule.mem_top : f ∈ M)
    have hqi : (idealQ F).mkQ i = 0 := (Submodule.Quotient.mk_eq_zero (idealQ F)).mpr hi
    change (idealQ F).mkQ (b + i) ∈ _
    rw [map_add, hqi, add_zero, ← Submodule.map_span]; exact Submodule.mem_map_of_mem hb
  have hZ12_le_M : spanZ1 F ⊔ spanZ2 F ≤ M := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, ss, hss, rfl⟩
      refine Submodule.mem_sup_left (Submodule.subset_span (ut3BBasisSet_def F ▸ Or.inr ?_))
      have h := pad_to_ut3BBasisSetB (F := F) (r := []) (ss := ss) (ts := []) j 0 0
        (by simp) hss (by simp) (Or.inl rfl)
      rw [yPrefixPoly_nil, optFactor_zero, mul_one, one_mul, fromFreeAlgebra_toFreeAlgebra] at h
      exact h
    · rintro _ ⟨j, k, ss, ts, hss, hts, rfl⟩
      refine Submodule.mem_sup_left (Submodule.subset_span (ut3BBasisSet_def F ▸ Or.inr ?_))
      have h := pad_to_ut3BBasisSetB (F := F) (r := []) (ss := ss) (ts := ts) j k 1
        (by simp) hss hts (Or.inr rfl)
      rw [yPrefixPoly_nil, optFactor_one, one_mul, ← map_mul, fromFreeAlgebra_toFreeAlgebra] at h
      exact h
  have hC_le_M : spanCEven F ⊔ spanZ1 F ⊔ spanZ2 F ⊔ idealQ F ≤ M := by
    refine sup_le (sup_le (sup_le (Submodule.span_le.mpr ?_) ?_) ?_) le_sup_right
    · rintro _ ⟨p, hp, rfl⟩
      refine Submodule.mem_sup_left (Submodule.subset_span (ut3BBasisSet_def F ▸ Or.inl ?_))
      exact ut3BBasisSetA_def F ▸ ⟨[], p, 1, by simp, hp, Or.inr rfl, by simp,
        by simp [yPrefixPoly_nil]⟩
    · exact le_trans le_sup_left hZ12_le_M
    · exact le_trans le_sup_right hZ12_le_M
  have hA_mul_Ceven : ∀ {a u : NonUnitalFreeAlgebra F SuperVar},
      a ∈ ut3BBasisSetA F → u ∈ spanCEven F → a * u ∈ M := by
    intro a u ha hu
    rw [ut3BBasisSetA_eq_image_embedY] at ha
    obtain ⟨g, _, rfl⟩ := ha
    induction hu using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      obtain ⟨p, _, rfl⟩ := hx
      rw [← map_mul]
      exact sup_le_sup (Submodule.span_mono (ut3BBasisSet_def F ▸ Set.subset_union_left))
        (le_rfl : idealQ F ≤ idealQ F) (embedY_mem_span_ut3BBasisSetA_sup_idealQ (g * p))
  have hY_mul_all : ∀ {g : NonUnitalFreeAlgebra F ℕ} {v : NonUnitalFreeAlgebra F SuperVar},
      v ∈ spanCEven F ⊔ spanZ1 F ⊔ spanZ2 F ⊔ idealQ F → embedY F g * v ∈ M := by
    intro g v hv
    obtain ⟨ab, hab, q, hq, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c1, hc1, z2, hz2, rfl⟩ := Submodule.mem_sup.mp hab
    obtain ⟨ce, hce, z1, hz1, rfl⟩ := Submodule.mem_sup.mp hc1
    obtain ⟨a, ha, i, hi, heq⟩ :=
      Submodule.mem_sup.mp (embedY_mem_span_ut3BBasisSetA_sup_idealQ g)
    clear hv hab hc1
    rw [mul_add, ← heq, add_mul]; clear heq
    refine add_mem (add_mem ?_ (Submodule.mem_sup_right ((isT2Ideal_idealQ F).2.1 _ hi _)))
      (Submodule.mem_sup_right ((isT2Ideal_idealQ F).1 _ _ hq))
    induction ha using Submodule.span_induction with
    | zero => simp
    | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
    | smul r p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hp
    | mem b hb =>
      rw [mul_add, mul_add]
      exact add_mem (add_mem (hA_mul_Ceven hb hce)
        (ut3BBasisSetA_mul_Z12_mem hb (Submodule.mem_sup_left hz1)))
        (ut3BBasisSetA_mul_Z12_mem hb (Submodule.mem_sup_right hz2))
  have hsorted_Y : ∀ ys : List ℕ,
      neProd (ys.map (NonUnitalFreeAlgebra.of (R := F) ∘ SuperVar.y)) =
        embedY F (neProd (ys.map NonUnitalFreeAlgebra.of)) := fun ys ↦ by
    rw [map_neProd, List.map_map]
    refine congrArg neProd (List.map_congr_left fun i _ ↦ ?_)
    simp [embedY_def]
  have hsorted_Z_mem : ∀ zs : List ℕ, zs ≠ [] →
      neProd (zs.map (NonUnitalFreeAlgebra.of (R := F) ∘ SuperVar.z)) ∈
        spanZ1 F ⊔ spanZ2 F ⊔ idealQ F := by
    intro zs hzs
    rcases zs with _ | ⟨j₁, _ | ⟨j₂, _ | ⟨j₃, tl⟩⟩⟩
    · contradiction
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (of_z_mem_spanZ1 F j₁))
    · simp only [List.map_cons, List.map_nil, neProd_cons_cons, neProd_singleton,
        Function.comp_apply]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (spanZ1_mul_spanZ1 (of_z_mem_spanZ1 F j₁) (of_z_mem_spanZ1 F j₂)))
    · refine Submodule.mem_sup_right ?_
      have h123 : NonUnitalFreeAlgebra.of (.z j₁) * NonUnitalFreeAlgebra.of (.z j₂) *
          NonUnitalFreeAlgebra.of (.z j₃) ∈ idealQ F :=
        odd_mul_odd_mul_odd_mem_idealQ (of_z_mem_freeSuperGrading_one F j₁)
          (of_z_mem_freeSuperGrading_one F j₂) (of_z_mem_freeSuperGrading_one F j₃)
      cases tl with
      | nil => simpa [List.map_cons, neProd_cons_cons, mul_assoc] using h123
      | cons j₄ tl' =>
        have hsplit : (j₁ :: j₂ :: j₃ :: j₄ :: tl').map
            (NonUnitalFreeAlgebra.of (R := F) ∘ SuperVar.z) =
            [NonUnitalFreeAlgebra.of (.z j₁), NonUnitalFreeAlgebra.of (.z j₂),
              NonUnitalFreeAlgebra.of (.z j₃)] ++
              (j₄ :: tl').map (NonUnitalFreeAlgebra.of ∘ SuperVar.z) := rfl
        rw [hsplit, neProd_append_of_ne_nil (by simp) (by simp), neProd_cons_cons,
          neProd_cons_cons, neProd_singleton, ← mul_assoc]
        exact (isT2Ideal_idealQ F).2.1 _ h123 _
  rw [eq_top_iff]; rintro f -
  obtain ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, rfl⟩ := eq_sum_sorted_mul_commutators f
  refine add_mem (add_mem ?_ ?_) ?_
  · clear hf₂ hf₃
    induction hf₁ using Submodule.span_induction with
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha
    | mem g hg =>
      obtain ⟨xs, hxs, hord, rfl⟩ := hg
      obtain ⟨ys, zs, _, rfl⟩ := split_sorted_superVar_B xs hord
      cases ys with
      | nil =>
        cases zs with
        | nil => simp at hxs
        | cons j tl =>
          have hz_mem := hsorted_Z_mem (j :: tl) (List.cons_ne_nil _ _)
          simpa [List.map_map] using (sup_le hZ12_le_M le_sup_right) hz_mem
      | cons i ytl =>
        cases zs with
        | nil =>
          have h1 : neProd (((i :: ytl).map SuperVar.y ++ ([] : List ℕ).map SuperVar.z).map
              (NonUnitalFreeAlgebra.of (R := F))) =
              embedY F (neProd ((i :: ytl).map NonUnitalFreeAlgebra.of)) := by
            simpa [List.map_map] using hsorted_Y (i :: ytl)
          rw [h1]
          exact sup_le_sup (Submodule.span_mono (ut3BBasisSet_def F ▸ Set.subset_union_left))
            (le_rfl : idealQ F ≤ idealQ F) (embedY_mem_span_ut3BBasisSetA_sup_idealQ _)
        | cons j ztl =>
          rw [List.map_append, neProd_append_of_ne_nil (by simp) (by simp), List.map_map,
            List.map_map, hsorted_Y (i :: ytl)]
          obtain ⟨z, hz, q, hq, heq⟩ := Submodule.mem_sup.mp
            (hsorted_Z_mem (j :: ztl) (List.cons_ne_nil _ _))
          rw [← heq, mul_add]
          refine add_mem ?_ (Submodule.mem_sup_right ((isT2Ideal_idealQ F).1 _ _ hq))
          obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
          exact hY_mul_all (add_mem
            (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hz₁)))
            (Submodule.mem_sup_left (Submodule.mem_sup_right hz₂)))
  · clear hf₁ hf₃
    induction hf₂ using Submodule.span_induction with
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha
    | mem g hg =>
      obtain ⟨ps, hps, hc, rfl⟩ := hg
      exact hC_le_M (neProd_varCommutator_mem_mod_idealQ hps hc)
  · clear hf₁ hf₂
    induction hf₃ using Submodule.span_induction with
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha
    | mem g hg =>
      obtain ⟨xs, ps, hxs, hord, hps, hc, rfl⟩ := hg
      obtain ⟨ys, zs, _, rfl⟩ := split_sorted_superVar_B xs hord
      have hps_mem := neProd_varCommutator_mem_mod_idealQ hps hc
      cases ys with
      | nil =>
        cases zs with
        | nil => simp at hxs
        | cons j tl =>
          have hzs_mem : neProd ((([] : List ℕ).map SuperVar.y ++ (j :: tl).map SuperVar.z).map
              (NonUnitalFreeAlgebra.of (R := F))) ∈ spanZ1 F ⊔ spanZ2 F ⊔ idealQ F := by
            simpa [List.map_map] using hsorted_Z_mem (j :: tl) (List.cons_ne_nil _ _)
          obtain ⟨z, hz, q, hq, heq⟩ := Submodule.mem_sup.mp hzs_mem
          rw [← heq, add_mul]
          exact add_mem ((sup_le hZ12_le_M le_sup_right) (spanZ12_mul_commBlock_mem hz hps_mem))
            (Submodule.mem_sup_right ((isT2Ideal_idealQ F).2.1 _ hq _))
      | cons i ytl =>
        cases zs with
        | nil =>
          have h1 : neProd (((i :: ytl).map SuperVar.y ++ ([] : List ℕ).map SuperVar.z).map
              (NonUnitalFreeAlgebra.of (R := F))) =
              embedY F (neProd ((i :: ytl).map NonUnitalFreeAlgebra.of)) := by
            simpa [List.map_map] using hsorted_Y (i :: ytl)
          rw [h1]
          exact hY_mul_all hps_mem
        | cons j ztl =>
          rw [List.map_append, neProd_append_of_ne_nil (by simp) (by simp), List.map_map,
            List.map_map, hsorted_Y (i :: ytl), mul_assoc]
          obtain ⟨z, hz, q, hq, heq⟩ := Submodule.mem_sup.mp
            (hsorted_Z_mem (j :: ztl) (List.cons_ne_nil _ _))
          rw [← heq, add_mul, mul_add]
          have hzp : z * neProd ps ∈ spanCEven F ⊔ spanZ1 F ⊔ spanZ2 F ⊔ idealQ F := by
            obtain ⟨z12, hz12, q', hq', heq'⟩ :=
              Submodule.mem_sup.mp (spanZ12_mul_commBlock_mem hz hps_mem)
            rw [← heq']
            obtain ⟨z1, hz1, z2, hz2, rfl⟩ := Submodule.mem_sup.mp hz12
            exact add_mem
              (add_mem
                (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hz1)))
                (Submodule.mem_sup_left (Submodule.mem_sup_right hz2)))
              (Submodule.mem_sup_right hq')
          exact add_mem (hY_mul_all hzp)
            (Submodule.mem_sup_right ((isT2Ideal_idealQ F).1 _ _ ((isT2Ideal_idealQ F).2.1 _ hq _)))

end SpanningModQ

end Papers.arxiv_2105_03359
