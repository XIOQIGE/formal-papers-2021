module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó, "On
   Small Types in Univalent Foundations", arXiv:2111.00482 (v5),
   https://arxiv.org/abs/2111.00482, DOI: https://doi.org/10.46298/lmcs-19(2:8)2023. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00482.LiftingAndTarski
public import Papers.arxiv_2111_00482.TruncationsAndQuotients

/-!
# Families and Subsets (`arXiv:2111.00482v5`, Section 6)

Formalization of Section 6 ("Families and Subsets") of Tom de Jong and Martín Hötzel Escardó,
*On Small Types in Univalent Foundations* (`arXiv:2111.00482v5`):

- All-subset completeness on $\mathcal{L}_{\mathcal{V}}(P_{\mathcal{U}})$ forces $P_{\mathcal{U}}$
  to be $\mathcal{V}$-small independently of the subset universe $\mathcal{T}$.
- Total spaces $\mathbb{T}(S) :\equiv \Sigma_{x : X}(x \in S)$, $\mathcal{V}$-small and
  $\mathcal{V}$-covered subsets (`IsSmallSubset`, `SmallTotalSpaceSubset`, `CoveredSubset`,
  `IsCoveredSubset`), showing small total space implies $\mathcal{V}$-covered while the converse on
  $\Omega_{\mathcal{U}}$ implies $\mathrm{Propositional\text{-}Resizing}_{\mathcal{U},\mathcal{V}}$
  via the doubleton subset $S_P(Q) :\equiv (Q = P) \vee (Q = \mathsf{1}_{\mathcal{U}})$, and
  proving for locally $\mathcal{V}$-small sets $X$ that every $\mathcal{V}$-covered
  $\mathcal{V}$-valued subset is $\mathcal{V}$-small iff set replacement holds into $X$.
- The directed iterate subset $\{\bot, f(\bot), f^2(\bot), \dots\}$ is $\mathcal{U}_0$-covered
  and its supremum in a poset with suprema for $\mathcal{U}_0$-covered subsets yields the least
  fixed point of any $\mathcal{U}_0$-Scott-continuous endofunction (`iterateSubset_isCoveredZero`,
  `isLeastFixpoint_iterateSubset_sup`), alongside its non-stabilizing $\mathbb{N}$ and stabilizing
  $\mathrm{Fin}(m + 1)$ cases and the equivalence between embeddings $I \hookrightarrow X$
  ($I : \mathcal{V}$) and subsets $X \to \Omega_{\mathcal{U} \sqcup \mathcal{V}}$ with
  $\mathcal{V}$-small total spaces.
- Exact equivalence between $\mathcal{V}$-covered subsets
  $X \to \Omega_{\mathcal{U} \sqcup \mathcal{V}}$ and $\mathcal{V}$-indexed families $I \to X$,
  and equivalence of completeness for $\mathcal{V}$-covered subsets and $\mathcal{V}$-indexed
  families.
- Impredicative comparison under $\Omega\text{-}\mathrm{Resizing}_{\mathcal{T},\mathcal{U}_0}$ and
  $\Omega\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{U}_0}$ equating all-subset,
  $\mathcal{U}$-covered-subset, $\mathcal{U}$-small-subset, and $\mathcal{U}$-family completeness
  on a poset $X : \mathcal{U}$.

## Main declarations

- `Papers.arxiv_2111_00482.HasSubsetSuprema`, `SubsetSuprema`,
  `smallType_of_lifting_subsetSuprema`, `small_of_lifting_hasSubsetSuprema`
- `Papers.arxiv_2111_00482.TotalSpace`, `TotalSpace.fst_isHoTTEmbedding`, `totalSpaceUnivEquiv`
- `Papers.arxiv_2111_00482.IsSmallSubset`, `CoveredSubset`, `IsCoveredSubset`,
  `CoveredSubset.ofSmallTotalSpace`, `isCoveredSubset_of_isSmallSubset`
- `Papers.arxiv_2111_00482.doubletonSubset`, `propositionalResizing_of_covered_small_totalSpace`
- `Papers.arxiv_2111_00482.covered_small_iff_image_small_of_isLocallySmall`,
  `covered_small_iff_image_small_same_of_isLocallySmall`
- `Papers.arxiv_2111_00482.IsScottContinuous`, `isLeastFixpoint_sup_iterate`, `iterateSubset`,
  `totalSpaceIterateEquivNat`, `totalSpaceIterateEquivFin`, `iterateSubset_isCoveredZero`,
  `isLeastFixpoint_iterateSubset_sup`
- `Papers.arxiv_2111_00482.SmallEmbedding`, `SmallTotalSpaceSubset`,
  `smallEmbeddingEquivSmallTotalSpaceSubset`
- `Papers.arxiv_2111_00482.coveredSubset_eq_of_subset_eq`, `coveredSubsetEquivFamily`
- `Papers.arxiv_2111_00482.hasCoveredSubsetSuprema_iff_hasFamilySuprema`
- `Papers.arxiv_2111_00482.impredicative_comparison`, `impredicative_comparison_max`,
  `impredicative_comparison_uniform`

## Source correspondence

- Section 6:
  - $\mathcal{T}$-valued subsets (`fscd-lmcs.tex:2373–2376`) and Thm 6.2
    (`fscd-lmcs.tex:2378–2394`): `HasSubsetSuprema`, `SubsetSuprema`,
    `smallType_of_lifting_subsetSuprema`, `small_of_lifting_hasSubsetSuprema`,
    `propositionalResizing_of_lifting_hasSubsetSuprema`.
  - Total space (`fscd-lmcs.tex:2396–2404`): `TotalSpace`, `TotalSpace.fst_isHoTTEmbedding`,
    `totalSpaceUnivEquiv`, `small_totalSpace_univ_iff`.
  - $\mathcal{V}$-small and $\mathcal{V}$-covered subsets (`fscd-lmcs.tex:2411–2422`):
    `IsSmallSubset`, `SmallTotalSpaceSubset`, `CoveredSubset`, `IsCoveredSubset`,
    `CoveredSubset.ofSmallTotalSpace`, `isCoveredSubset_of_small_totalSpace`,
    `isCoveredSubset_of_isSmallSubset`.
  - Prop 6.5 (`fscd-lmcs.tex:2429–2448`): `doubletonSubset`,
    `subsingleton_totalSpace_doubletonSubset_iff`,
    `propositionalResizing_of_covered_small_totalSpace`.
  - Prop 6.6 (`fscd-lmcs.tex:2454–2492`):
    `covered_small_iff_image_small_of_isLocallySmall`,
    `covered_small_iff_image_small_same_of_isLocallySmall`.
  - §6 prose on $\mathcal{U}_0$-covered iterate subsets and least fixed points
    (`fscd-lmcs.tex:2507–2514`) and embedding/small-total-space correspondence
    (`fscd-lmcs.tex:2516–2521`): `IsScottContinuous`, `isLeastFixpoint_sup_iterate`,
    `iterateSubset`, `iterateCoveredSubset`, `iterateSubset_isCoveredZero`,
    `isLeastFixpoint_iterateSubset_sup`, `isLeastFixpoint_iterateSubset_sup_of_directed`,
    `totalSpaceIterateEquivNat`, `totalSpaceIterateEquivFin`,
    `totalSpaceIterate_small_zero_of_decidable_dichotomy`, `SmallEmbedding`,
    `smallEmbeddingEquivSmallTotalSpaceSubset`.
  - Thm 6.7 (`fscd-lmcs.tex:2523–2548`) and Cor 6.8 (`fscd-lmcs.tex:2550–2560`):
    `subsetCover_eq_of_subset_eq`, `coveredSubset_eq_of_subset_eq`, `coveredSubsetEquivFamily`,
    `hasCoveredSubsetSuprema_iff_hasFamilySuprema`.
  - Thm 6.9 (`fscd-lmcs.tex:2565–2591`) and closing remark
    (`fscd-lmcs.tex:2593–2600`): `HasSmallTotalSpaceSubsetSuprema`, `impredicative_comparison`,
    `impredicative_comparison_max`, `impredicative_comparison_uniform`,
    `hasFamilySuprema_of_le_universe`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_00482

/-! ### All Subsets and the Lifting Counterexample -/

/-- A poset $X : \mathcal{U}$ has suprema for all $\mathcal{T}$-valued subsets. -/
def HasSubsetSuprema.{t, u} (X : Type u) [PartialOrder X] : Prop :=
  ∀ S : X → Omega.{t}, ∃ s : X, IsLUB { x : X | (S x).Holds } s

/-- Constructive structure providing suprema for all $\mathcal{T}$-valued subsets of $X$. -/
def SubsetSuprema.{t, u} (X : Type u) [PartialOrder X] : Type (max u (t + 1)) :=
  ∀ S : X → Omega.{t}, { s : X // IsLUB { x : X | (S x).Holds } s }

/-- An element $g$ of $X$ is the supremum of $x \mapsto \mathsf{1}_{\mathcal{T}}$ iff $g$ is
greatest in $X$. -/
theorem isLUB_powersetUniv_iff_isGreatestEl.{t, u} {X : Type u} [PartialOrder X] (g : X) :
    IsLUB { x : X | (Powerset.univ.{t, u} (X := X) x).Holds } g ↔ IsGreatestEl g :=
  ⟨fun hg _ ↦ hg.1 (Omega.holds_true.mpr trivial),
   fun hg ↦ ⟨fun x _ ↦ hg x, fun _ hu ↦ hu (Omega.holds_true.mpr trivial)⟩⟩

/-- Constructively, if $\mathcal{L}_{\mathcal{V}}(P_{\mathcal{U}})$ has suprema for all
$\mathcal{T}$-valued subsets, then $P_{\mathcal{U}}.\mathrm{Carrier}$ is $\mathcal{V}$-small
independently of $\mathcal{T}$. -/
def smallType_of_lifting_subsetSuprema.{v, u, t} {P : Omega.{u}}
    (hSup : SubsetSuprema.{t, max (v + 1) u} (Lifting.{v, u} P)) :
    SmallType.{v, u} P.Carrier :=
  let s := hSup (Powerset.univ.{t, max (v + 1) u})
  smallType_of_lifting_isMaximalEl
    ((isLUB_powersetUniv_iff_isGreatestEl.{t} s.1).mp s.2).isMaximalEl

/-- If $\mathcal{L}_{\mathcal{V}}(P_{\mathcal{U}})$ has suprema for all subsets
$\mathcal{L}_{\mathcal{V}}(P_{\mathcal{U}}) \to \Omega_{\mathcal{T}}$, then $P_{\mathcal{U}}$
is $\mathcal{V}$-small independently of $\mathcal{T}$. -/
theorem small_of_lifting_hasSubsetSuprema.{v, u, t} (P : Omega.{u})
    (hSup : HasSubsetSuprema.{t, max (v + 1) u} (Lifting.{v, u} P)) :
    Small.{v} P.Carrier := by
  obtain ⟨g, hg⟩ := hSup (Powerset.univ.{t, max (v + 1) u})
  exact (lifting_hasMaximalEl_iff_small P).mp
    ⟨g, ((isLUB_powersetUniv_iff_isGreatestEl.{t} g).mp hg).isMaximalEl⟩

/-- If every lifting $\mathcal{L}_{\mathcal{V}}(P)$ ($P : \Omega_{\mathcal{U}}$) has suprema
for all $\mathcal{T}$-valued subsets, then
$\mathrm{Propositional\text{-}Resizing}_{\mathcal{U},\mathcal{V}}$ holds. -/
theorem propositionalResizing_of_lifting_hasSubsetSuprema.{v, u, t}
    (hSup : ∀ P : Omega.{u}, HasSubsetSuprema.{t, max (v + 1) u} (Lifting.{v, u} P)) :
    PropositionalResizing.{v, u} := by
  intro P _
  have : Small.{v} (Omega.ofType P).Carrier :=
    small_of_lifting_hasSubsetSuprema.{v, u, t} (Omega.ofType P) (hSup (Omega.ofType P))
  exact small_map (Omega.equivCarrierOfType P)

/-! ### Total Spaces of Subsets, Iterate Chains, and Embeddings -/

/-- The total space $\mathbb{T}(S) :\equiv \Sigma_{x : X} (x \in S)$ of
$S : X \to \Omega_{\mathcal{T}}$. -/
def TotalSpace.{u, t} {X : Type u} (S : X → Omega.{t}) : Type (max u t) :=
  Σ x : X, (S x).Carrier

namespace TotalSpace

/-- Extensionality for $\mathbb{T}(S)$: equality depends only on the first projection. -/
@[ext]
lemma ext.{u, t} {X : Type u} {S : X → Omega.{t}} {a b : TotalSpace S} (h : a.1 = b.1) :
    a = b := by
  rcases a with ⟨x₁, p₁⟩; rcases b with ⟨x₂, p₂⟩; cases h
  exact congrArg (Sigma.mk x₁) (Subsingleton.elim p₁ p₂)

/-- Construct an element of $\mathbb{T}(S)$ from $x : X$ and a proof of `(S x).Holds`. -/
def mkOfHolds.{u, t} {X : Type u} {S : X → Omega.{t}} (x : X) (hx : (S x).Holds) : TotalSpace S :=
  ⟨x, Omega.toCarrier hx⟩

/-- The first projection $\mathrm{fst} : \mathbb{T}(S) \to X$ is a HoTT embedding. -/
theorem fst_isHoTTEmbedding.{u, t} {X : Type u} (S : X → Omega.{t}) :
    IsHoTTEmbedding (Sigma.fst : TotalSpace S → X) := by
  rw [isHoTTEmbedding_iff_subsingleton_fiber]
  intro x
  refine ⟨fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↦ ?_⟩
  cases TotalSpace.ext (h₁.trans h₂.symm)
  exact congrArg (Subtype.mk a₁) (Subsingleton.elim h₁ h₂)

/-- The range of $\mathrm{fst} : \mathbb{T}(S) \to X$ equals $\{x : X \mid x \in S\}$. -/
lemma range_fst_eq.{u, t} {X : Type u} (S : X → Omega.{t}) :
    Set.range (Sigma.fst : TotalSpace S → X) = { x : X | (S x).Holds } := by
  ext x; exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2.down.down, fun hx ↦ ⟨mkOfHolds x hx, rfl⟩⟩

end TotalSpace

/-- The total space of $x \mapsto \mathsf{1}_{\mathcal{T}}$ on $X$ is equivalent to $X$. -/
def totalSpaceUnivEquiv.{t, u} (X : Type u) :
    TotalSpace (Powerset.univ.{t, u} (X := X)) ≃ X where
  toFun a := a.1
  invFun x := TotalSpace.mkOfHolds x (Omega.holds_true.mpr trivial)
  left_inv _ := TotalSpace.ext rfl
  right_inv _ := rfl

/-- The total space of the full subset on $X$ is $\mathcal{V}$-small iff $X$ is
$\mathcal{V}$-small. -/
theorem small_totalSpace_univ_iff.{v, t, u} (X : Type u) :
    Small.{v} (TotalSpace (Powerset.univ.{t, u} (X := X))) ↔ Small.{v} X :=
  ⟨fun _ ↦ small_map (totalSpaceUnivEquiv.{t, u} X).symm,
   fun _ ↦ small_map (totalSpaceUnivEquiv.{t, u} X)⟩

/-- Image subset $x \mapsto \exists_{i : I}\,(x = \alpha(i))$ in
$\Omega_{\mathcal{U} \sqcup \mathcal{V}}$ of a family $\alpha : I \to X$. -/
def familyImageSubset.{v, u} {X : Type u} {I : Type v} (α : I → X) : X → Omega.{max u v} :=
  fun x ↦ Omega.ofType (MereExists fun i : I ↦ ULift.{max u v} (PLift (x = α i)))

@[simp]
lemma holds_familyImageSubset.{v, u} {X : Type u} {I : Type v} (α : I → X) (x : X) :
    (familyImageSubset α x).Holds ↔ ∃ i : I, x = α i := by
  simp only [familyImageSubset, Omega.holds_ofType, MereExists.nonempty_iff]
  exact ⟨fun ⟨i, ⟨⟨⟨h⟩⟩⟩⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i, ⟨⟨⟨h⟩⟩⟩⟩⟩

/-- Canonical surjection $I \to \mathbb{T}(\mathrm{im}(\alpha))$ sending $i$ to
$(\alpha(i), \lvert(i, \mathrm{refl})\rvert)$. -/
def familyImageCover.{v, u} {X : Type u} {I : Type v} (α : I → X) (i : I) :
    TotalSpace (familyImageSubset α) :=
  TotalSpace.mkOfHolds (α i) ((holds_familyImageSubset α (α i)).mpr ⟨i, rfl⟩)

/-- The canonical map $I \to \mathbb{T}(\mathrm{im}(\alpha))$ is surjective. -/
theorem familyImageCover_surjective.{v, u} {X : Type u} {I : Type v} (α : I → X) :
    Function.Surjective (familyImageCover α) := by
  rintro ⟨x, hx⟩
  obtain ⟨i, hi⟩ := (holds_familyImageSubset α x).mp hx.down.down
  exact ⟨i, TotalSpace.ext hi.symm⟩

/-- Iterate subset $\{\bot, f(\bot), f^2(\bot), \dots\} : X \to \Omega_{\mathcal{U}}$ of
$f : X \to X$ from $\bot : X$. -/
def iterateSubset.{u} {X : Type u} (f : X → X) (bot : X) : X → Omega.{u} :=
  familyImageSubset (fun n : ℕ ↦ f^[n] bot)

@[simp]
lemma holds_iterateSubset.{u} {X : Type u} (f : X → X) (bot x : X) :
    (iterateSubset f bot x).Holds ↔ ∃ n : ℕ, x = f^[n] bot :=
  holds_familyImageSubset _ x

/-- Canonical surjection $\mathbb{N} \to \mathbb{T}(\{\bot, f(\bot), \dots\})$ sending
$n \mapsto f^n(\bot)$. -/
def iterateCover.{u} {X : Type u} (f : X → X) (bot : X) (n : ℕ) :
    TotalSpace (iterateSubset f bot) :=
  familyImageCover (fun k : ℕ ↦ f^[k] bot) n

private lemma iterate_le_succ.{u} {X : Type u} [PartialOrder X] {f : X → X} {bot : X}
    (hf : Monotone f) (hBot : bot ≤ f bot) (n : ℕ) : f^[n] bot ≤ f^[n + 1] bot := by
  induction n with
  | zero => exact hBot
  | succ _ ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hf ih

/-- For monotone $f$ with $\bot \sqsubseteq f(\bot)$, $n \mapsto f^n(\bot)$ is monotone. -/
theorem iterate_mono.{u} {X : Type u} [PartialOrder X] {f : X → X} {bot : X}
    (hf : Monotone f) (hBot : bot ≤ f bot) : Monotone (fun n : ℕ ↦ f^[n] bot) :=
  monotone_nat_of_le_succ (iterate_le_succ hf hBot)

/-- The projection $\mathrm{fst} : \mathbb{T}(\{\bot, f(\bot), \dots\}) \to X$ is directed when
$f$ is monotone and $\bot \sqsubseteq f(\bot)$. -/
theorem iterateTotalSpace_isDirected.{u} {X : Type u} [PartialOrder X] {f : X → X} {bot : X}
    (hf : Monotone f) (hBot : bot ≤ f bot) :
    IsDirectedFamily (Sigma.fst : TotalSpace (iterateSubset f bot) → X) := by
  refine ⟨⟨iterateCover f bot 0⟩, fun a b ↦ ?_⟩
  obtain ⟨i, hi⟩ := (holds_iterateSubset f bot a.1).mp a.2.down.down
  obtain ⟨j, hj⟩ := (holds_iterateSubset f bot b.1).mp b.2.down.down
  exact ⟨iterateCover f bot (max i j),
    hi ▸ iterate_mono hf hBot (le_max_left i j), hj ▸ iterate_mono hf hBot (le_max_right i j)⟩

/-- Once $f^m(\bot) = f^{m+1}(\bot)$, all subsequent iterates $f^n(\bot)$ ($n \ge m$) equal
$f^m(\bot)$. -/
theorem iterate_eq_of_ge.{u} {X : Type u} {f : X → X} {bot : X} {m : ℕ}
    (hm : f^[m] bot = f^[m + 1] bot) {n : ℕ} (hmn : m ≤ n) : f^[n] bot = f^[m] bot := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hmn; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with hEq | hLt
    · exact congrArg (fun r ↦ f^[r] bot) hEq.symm
    · rw [Function.iterate_succ_apply', ih (Nat.le_of_lt_succ hLt),
        ← Function.iterate_succ_apply' f m bot, ← hm]

/-- If consecutive iterates differ below $m$, then $n \mapsto f^n(\bot)$ is injective on
$\{0, \dots, m\}$. -/
lemma iterate_inj_upto.{u} {X : Type u} [PartialOrder X] {f : X → X} {bot : X}
    (hf : Monotone f) (hBot : bot ≤ f bot) {m i j : ℕ}
    (hMin : ∀ k < m, f^[k] bot ≠ f^[k + 1] bot) (him : i ≤ m) (hjm : j ≤ m)
    (hVal : f^[i] bot = f^[j] bot) : i = j := by
  have hLt : ∀ {a b}, a < b → b ≤ m → f^[a] bot < f^[b] bot := fun hab hbm ↦
    lt_of_lt_of_le
      (lt_of_le_of_ne (iterate_le_succ hf hBot _) (hMin _ (lt_of_lt_of_le hab hbm)))
      (iterate_mono hf hBot hab)
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hVal (ne_of_lt (hLt h hjm))
  · exact h
  · exact absurd hVal.symm (ne_of_lt (hLt h him))

/-- When the iterate chain never stabilizes, its total space is equivalent to $\mathbb{N}$. -/
noncomputable def totalSpaceIterateEquivNat.{u} {X : Type u} [PartialOrder X] {f : X → X}
    {bot : X} (hf : Monotone f) (hBot : bot ≤ f bot)
    (hNe : ∀ m : ℕ, f^[m] bot ≠ f^[m + 1] bot) : ℕ ≃ TotalSpace (iterateSubset f bot) :=
  Equiv.ofBijective (iterateCover f bot)
    ⟨fun i j hij ↦ iterate_inj_upto hf hBot (m := max i j) (fun k _ ↦ hNe k)
      (le_max_left i j) (le_max_right i j) (congrArg Sigma.fst hij),
     familyImageCover_surjective _⟩

/-- When $m$ is least with $f^m(\bot) = f^{m+1}(\bot)$, the total space of the iterate subset is
equivalent to $\mathrm{Fin}(m + 1)$. -/
noncomputable def totalSpaceIterateEquivFin.{u} {X : Type u} [PartialOrder X] {f : X → X}
    {bot : X} (hf : Monotone f) (hBot : bot ≤ f bot) {m : ℕ}
    (hm : f^[m] bot = f^[m + 1] bot) (hMin : ∀ k < m, f^[k] bot ≠ f^[k + 1] bot) :
    Fin (m + 1) ≃ TotalSpace (iterateSubset f bot) :=
  Equiv.ofBijective (fun k : Fin (m + 1) ↦ iterateCover f bot k.1)
    ⟨fun i j hij ↦ Fin.ext (iterate_inj_upto hf hBot hMin
        (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2) (congrArg Sigma.fst hij)),
     fun ⟨x, hx⟩ ↦ by
      obtain ⟨n, hn⟩ := (holds_iterateSubset f bot x).mp hx.down.down
      by_cases hnm : n ≤ m
      · exact ⟨⟨n, Nat.lt_succ_of_le hnm⟩, TotalSpace.ext hn.symm⟩
      · exact ⟨⟨m, Nat.lt_succ_self m⟩,
          TotalSpace.ext ((iterate_eq_of_ge hm (Nat.le_of_not_le hnm)).symm.trans hn.symm)⟩⟩

/-- A map $f : X \to Y$ between posets is $\mathcal{V}$-Scott-continuous if it is monotone and
preserves suprema of all $\mathcal{V}$-indexed directed families. -/
def IsScottContinuous.{v, u, w} {X : Type u} [PartialOrder X] {Y : Type w} [PartialOrder Y]
    (f : X → Y) : Prop :=
  Monotone f ∧
    ∀ {I : Type v} (α : I → X), IsDirectedFamily α →
      ∀ s : X, IsLUB (Set.range α) s → IsLUB (Set.range (f ∘ α)) (f s)

/-- The identity map is $\mathcal{V}$-Scott-continuous on every poset. -/
theorem isScottContinuous_id.{v, u} {X : Type u} [PartialOrder X] :
    IsScottContinuous.{v} (id : X → X) :=
  ⟨monotone_id, fun _ _ _ hs ↦ hs⟩

/-- Every constant map is $\mathcal{V}$-Scott-continuous (since directed index types are
inhabited). -/
theorem isScottContinuous_const.{v, u, w} {X : Type u} [PartialOrder X] {Y : Type w}
    [PartialOrder Y] (c : Y) : IsScottContinuous.{v} (fun _ : X ↦ c) :=
  ⟨monotone_const, fun _ ⟨⟨i₀⟩, _⟩ _ _ ↦
    ⟨by rintro _ ⟨_, rfl⟩; exact le_rfl, fun _ hu ↦ hu ⟨i₀, rfl⟩⟩⟩

private lemma isLeastFixpoint_of_isLUB_iterate.{u} {X : Type u} [PartialOrder X]
    {f : X → X} (hf : IsScottContinuous.{0} f) {bot : X} (hBot : ∀ x : X, bot ≤ x)
    {s : X} (hs : IsLUB (Set.range (fun n : ℕ ↦ f^[n] bot)) s) :
    f s = s ∧ ∀ x : X, f x = x → s ≤ x := by
  let α : ℕ → X := fun n ↦ f^[n] bot
  have hDir : IsDirectedFamily α :=
    ⟨⟨0⟩, fun i j ↦ ⟨max i j,
      iterate_mono hf.1 (hBot _) (le_max_left i j),
      iterate_mono hf.1 (hBot _) (le_max_right i j)⟩⟩
  have hfs : IsLUB (Set.range (f ∘ α)) (f s) := hf.2 α hDir s hs
  have hfs_le : f s ≤ s := hfs.2 <| by
    rintro _ ⟨n, rfl⟩
    exact hs.1 ⟨n + 1, by simp [α, Function.iterate_succ_apply']⟩
  have hs_le : s ≤ f s := hs.2 <| by
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hBot (f s)
    | succ k => exact hfs.1 ⟨k, by simp [α, Function.iterate_succ_apply']⟩
  refine ⟨le_antisymm hfs_le hs_le, fun x hx ↦ hs.2 ?_⟩
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hBot x
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply' f k bot, ← hx]
    exact hf.1 ih

/-- Kleene's least fixed point theorem: for a $\mathcal{U}_0$-Scott-continuous endofunction
$f : X \to X$ on a $\mathcal{U}_0$-dcpo with least element $\bot$, the directed supremum of the
iterate chain $n \mapsto f^n(\bot)$ is the least fixed point of $f$. -/
theorem isLeastFixpoint_sup_iterate.{u} {X : Type u} [PartialOrder X] (D : DCPO.{0, u} X)
    {f : X → X} (hf : IsScottContinuous.{0} f) {bot : X} (hBot : ∀ x : X, bot ≤ x) :
    let α : ℕ → X := fun n ↦ f^[n] bot
    let hDir : IsDirectedFamily α :=
      ⟨⟨0⟩, fun i j ↦ ⟨max i j,
        iterate_mono hf.1 (hBot _) (le_max_left i j),
        iterate_mono hf.1 (hBot _) (le_max_right i j)⟩⟩
    let s : X := (D.dirSup α hDir).1
    f s = s ∧ ∀ x : X, f x = x → s ≤ x := by
  intro α hDir s
  exact isLeastFixpoint_of_isLUB_iterate hf hBot (D.dirSup α hDir).2

private lemma exists_least_or_forall_not_le {P : ℕ → Prop} (hDec : ∀ k, P k ∨ ¬ P k) :
    ∀ n : ℕ, (∃ m ≤ n, P m ∧ ∀ k < m, ¬ P k) ∨ (∀ k ≤ n, ¬ P k)
  | 0 => (hDec 0).elim
      (fun h0 ↦ Or.inl ⟨0, le_rfl, h0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩)
      (fun hn0 ↦ Or.inr fun _ hk ↦ (Nat.eq_zero_of_le_zero hk) ▸ hn0)
  | n + 1 => (exists_least_or_forall_not_le hDec n).elim
      (fun ⟨m, hmn, hm, hMin⟩ ↦ Or.inl ⟨m, Nat.le_succ_of_le hmn, hm, hMin⟩)
      (fun hNone ↦ (hDec (n + 1)).elim
        (fun hS ↦ Or.inl ⟨n + 1, le_rfl, hS, fun k hk ↦ hNone k (Nat.le_of_lt_succ hk)⟩)
        (fun hnS ↦ Or.inr fun k hk ↦ (Nat.eq_or_lt_of_le hk).elim
          (fun hEq ↦ hEq ▸ hnS) (fun hLt ↦ hNone k (Nat.le_of_lt_succ hLt))))

/-- With decidable equality on $X$ and a decision on whether the iterate chain stabilizes, the
total space of the iterate subset is $\mathcal{U}_0$-small. -/
theorem totalSpaceIterate_small_zero_of_decidable_dichotomy.{u} {X : Type u} [PartialOrder X]
    (hDec : HasDecidableEqProp X) {f : X → X} {bot : X} (hf : Monotone f) (hBot : bot ≤ f bot)
    (hDich : (∃ m : ℕ, f^[m] bot = f^[m + 1] bot) ∨ (∀ m : ℕ, f^[m] bot ≠ f^[m + 1] bot)) :
    Small.{0} (TotalSpace (iterateSubset f bot)) := by
  rcases hDich with ⟨n, hn⟩ | hNe
  · rcases exists_least_or_forall_not_le
        (P := fun k ↦ f^[k] bot = f^[k + 1] bot) (fun k ↦ hDec _ _) n with
      ⟨m, _, hm, hMin⟩ | hNone
    · exact (nonempty_smallType_iff_small _).mp
        ⟨⟨Fin (m + 1), totalSpaceIterateEquivFin hf hBot hm hMin⟩⟩
    · exact False.elim (hNone n le_rfl hn)
  · exact (nonempty_smallType_iff_small _).mp ⟨⟨ℕ, totalSpaceIterateEquivNat hf hBot hNe⟩⟩

/-- A HoTT embedding $e : I \hookrightarrow X$ with domain $I : \mathcal{V}$. -/
structure SmallEmbedding.{v, u} (X : Type u) : Type (max (v + 1) u) where
  /-- The $\mathcal{V}$-small domain $I : \mathcal{V}$. -/
  domain : Type v
  /-- The underlying map $e : I \to X$. -/
  toFun : domain → X
  /-- Proof that `toFun` is a HoTT embedding. -/
  isEmbedding : IsHoTTEmbedding toFun

/-- A subset $S : X \to \Omega_{\mathcal{T}}$ with a $\mathcal{V}$-small total space. -/
structure SmallTotalSpaceSubset.{v, t, u} (X : Type u) : Type (max u (v + 1) (t + 1)) where
  /-- The underlying subset $S : X \to \Omega_{\mathcal{T}}$. -/
  subset : X → Omega.{t}
  /-- Equivalence witnessing that $\mathbb{T}(S)$ is $\mathcal{V}$-small. -/
  smallTotalSpace : SmallType.{v, max u t} (TotalSpace subset)

/-- Precomposing a HoTT embedding with an equivalence yields a HoTT embedding. -/
theorem isHoTTEmbedding_comp_equiv.{v, t, u} {I : Type v} {Y : Type t} {X : Type u}
    {f : Y → X} (hf : IsHoTTEmbedding f) (e : I ≃ Y) : IsHoTTEmbedding (f ∘ e) := by
  rw [isHoTTEmbedding_iff_subsingleton_fiber] at hf ⊢
  intro x; refine ⟨fun ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ ↦ ?_⟩
  cases e.injective (congrArg Subtype.val ((hf x).allEq ⟨e i₁, h₁⟩ ⟨e i₂, h₂⟩))
  exact congrArg (Subtype.mk i₁) (Subsingleton.elim h₁ h₂)

/-- For a HoTT embedding $e : I \hookrightarrow X$, $I \to \mathbb{T}(\mathrm{im}(e))$ is
bijective. -/
theorem familyImageCover_bijective_of_isEmbedding.{v, u} {X : Type u} {I : Type v}
    {e : I → X} (he : IsHoTTEmbedding e) : Function.Bijective (familyImageCover e) :=
  ⟨fun i₁ i₂ h ↦ congrArg Subtype.val
    (((isHoTTEmbedding_iff_subsingleton_fiber e).mp he (e i₂)).allEq
      ⟨i₁, congrArg Sigma.fst h⟩ ⟨i₂, rfl⟩),
   familyImageCover_surjective e⟩

/-- Exact equivalence between HoTT embeddings $I \hookrightarrow X$ ($I : \mathcal{V}$) and
subsets $X \to \Omega_{\mathcal{U} \sqcup \mathcal{V}}$ with $\mathcal{V}$-small total spaces. -/
noncomputable def smallEmbeddingEquivSmallTotalSpaceSubset.{v, u} (X : Type u) :
    SmallEmbedding.{v, u} X ≃ SmallTotalSpaceSubset.{v, max u v, u} X where
  toFun E := ⟨familyImageSubset E.toFun, ⟨E.domain,
    Equiv.ofBijective (familyImageCover E.toFun)
      (familyImageCover_bijective_of_isEmbedding E.isEmbedding)⟩⟩
  invFun A := ⟨A.smallTotalSpace.1, Sigma.fst ∘ A.smallTotalSpace.2,
    isHoTTEmbedding_comp_equiv (TotalSpace.fst_isHoTTEmbedding A.subset) A.smallTotalSpace.2⟩
  left_inv E := by cases E; rfl
  right_inv A := by
    rcases A with ⟨S, ⟨I, e⟩⟩
    have hS : familyImageSubset (Sigma.fst ∘ e) = S := by
      funext x; apply Omega.ext; rw [holds_familyImageSubset]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2.down.down, fun hx ↦
        ⟨e.symm (TotalSpace.mkOfHolds x hx),
          (congrArg Sigma.fst (e.apply_symm_apply (TotalSpace.mkOfHolds x hx))).symm⟩⟩
    have hEq : ∀ {S₁ S₂ : X → Omega.{max u v}} {e₁ : I ≃ TotalSpace S₁} {e₂ : I ≃ TotalSpace S₂},
        S₁ = S₂ → (∀ i, (e₁ i).1 = (e₂ i).1) →
        (⟨S₁, ⟨I, e₁⟩⟩ : SmallTotalSpaceSubset.{v, max u v, u} X) = ⟨S₂, ⟨I, e₂⟩⟩ := by
      rintro S₁ _ e₁ e₂ rfl hFst; congr 1; apply congrArg (Sigma.mk I); ext i; exact hFst i
    exact hEq hS (fun _ ↦ rfl)

/-! ### Covered Subsets and Propositional Resizing -/

/-- Lift a surjective function $f : X \to Y$ to a term of `IsHoTTSurjection f`. -/
noncomputable def isHoTTSurjection_of_surjective.{u, v} {X : Type u} {Y : Type v} {f : X → Y}
    (hf : Function.Surjective f) : IsHoTTSurjection f :=
  fun y ↦ Classical.choice (let ⟨x, hx⟩ := hf y; ⟨Trunc.mk ⟨x, hx⟩⟩)

/-- A $\mathcal{V}$-covered subset of $X : \mathcal{U}$: $S : X \to \Omega_{\mathcal{T}}$ with
$I : \mathcal{V}$ and a HoTT surjection $e : I \twoheadrightarrow \mathbb{T}(S)$. -/
structure CoveredSubset.{v, t, u} (X : Type u) : Type (max u (v + 1) (t + 1)) where
  /-- The underlying subset $S : X \to \Omega_{\mathcal{T}}$. -/
  subset : X → Omega.{t}
  /-- The $\mathcal{V}$-small covering index type $I : \mathcal{V}$. -/
  index : Type v
  /-- The covering map $e : I \to \mathbb{T}(S)$. -/
  cover : index → TotalSpace subset
  /-- Witness that `cover` is a HoTT surjection. -/
  isSurjective : IsHoTTSurjection cover

/-- Propositional assertion that $S : X \to \Omega_{\mathcal{T}}$ is $\mathcal{V}$-small
(i.e. its total space $\mathbb{T}(S)$ is $\mathcal{V}$-small). -/
def IsSmallSubset.{v, t, u} {X : Type u} (S : X → Omega.{t}) : Prop :=
  Small.{v} (TotalSpace S)

/-- A subset $S : X \to \Omega_{\mathcal{T}}$ is $\mathcal{V}$-small iff its total space
$\mathbb{T}(S)$ admits a `SmallType.{v}` witness. -/
theorem isSmallSubset_iff_nonempty_smallType.{v, t, u} {X : Type u} (S : X → Omega.{t}) :
    IsSmallSubset.{v, t, u} S ↔ Nonempty (SmallType.{v, max u t} (TotalSpace S)) :=
  (nonempty_smallType_iff_small (TotalSpace S)).symm

/-- Propositional assertion that $S : X \to \Omega_{\mathcal{T}}$ is $\mathcal{V}$-covered. -/
def IsCoveredSubset.{v, t, u} {X : Type u} (S : X → Omega.{t}) : Prop :=
  ∃ (I : Type v) (e : I → TotalSpace S), Nonempty (IsHoTTSurjection e)

/-- A subset $S$ is $\mathcal{V}$-covered iff some $e : I \to \mathbb{T}(S)$ ($I : \mathcal{V}$)
is surjective. -/
theorem isCoveredSubset_iff_exists_surjective.{v, t, u} {X : Type u} (S : X → Omega.{t}) :
    IsCoveredSubset.{v, t, u} S ↔ ∃ (I : Type v) (e : I → TotalSpace S), Function.Surjective e := by
  simp only [IsCoveredSubset, nonempty_isHoTTSurjection_iff_surjective]

/-- Extract `IsCoveredSubset` from a `CoveredSubset`. -/
theorem CoveredSubset.isCovered.{v, t, u} {X : Type u} (C : CoveredSubset.{v, t, u} X) :
    IsCoveredSubset.{v, t, u} C.subset :=
  ⟨C.index, C.cover, ⟨C.isSurjective⟩⟩

/-- Constructively, every subset $S$ with a $\mathcal{V}$-small total space is
$\mathcal{V}$-covered. -/
def CoveredSubset.ofSmallTotalSpace.{v, t, u} {X : Type u}
    (S : X → Omega.{t}) (w : SmallType.{v, max u t} (TotalSpace S)) : CoveredSubset.{v, t, u} X :=
  ⟨S, w.1, w.2, fun y ↦ Trunc.mk ⟨w.2.symm y, w.2.apply_symm_apply y⟩⟩

/-- Every subset with a $\mathcal{V}$-small total space is $\mathcal{V}$-covered. -/
theorem isCoveredSubset_of_small_totalSpace.{v, t, u} {X : Type u}
    (S : X → Omega.{t}) (h : Small.{v} (TotalSpace S)) : IsCoveredSubset.{v, t, u} S := by
  obtain ⟨w⟩ := (nonempty_smallType_iff_small (TotalSpace S)).mpr h
  exact (CoveredSubset.ofSmallTotalSpace S w).isCovered

/-- Every $\mathcal{V}$-small subset is $\mathcal{V}$-covered. -/
theorem isCoveredSubset_of_isSmallSubset.{v, t, u} {X : Type u}
    (S : X → Omega.{t}) (h : IsSmallSubset.{v, t, u} S) : IsCoveredSubset.{v, t, u} S :=
  isCoveredSubset_of_small_totalSpace S h

/-- The iterate subset $\{\bot, f(\bot), f^2(\bot), \dots\}$ as a $\mathcal{U}_0$-covered
subset. -/
noncomputable def iterateCoveredSubset.{u} {X : Type u} (f : X → X) (bot : X) :
    CoveredSubset.{0, u, u} X :=
  ⟨iterateSubset f bot, ℕ, iterateCover f bot,
    isHoTTSurjection_of_surjective (familyImageCover_surjective _)⟩

/-- The iterate subset $\{\bot, f(\bot), f^2(\bot), \dots\}$ is $\mathcal{U}_0$-covered. -/
theorem iterateSubset_isCoveredZero.{u} {X : Type u} (f : X → X) (bot : X) :
    IsCoveredSubset.{0, u, u} (iterateSubset f bot) :=
  (iterateCoveredSubset f bot).isCovered

/-- The doubleton subset $S_P(Q) :\equiv (Q = P) \vee (Q = \mathsf{1}_{\mathcal{U}})$ on
$\Omega_{\mathcal{U}}$, defined in $\Omega_{\mathcal{U}}$ via local $\mathcal{U}$-smallness. -/
def doubletonSubset.{u} (P : Omega.{u}) : Omega.{u} → Omega.{u} :=
  fun Q ↦ Omega.ofType (MereOr (Q.Carrier ≃ P.Carrier) (Q.Carrier ≃ Omega.true.Carrier))

@[simp]
lemma holds_doubletonSubset.{u} (P Q : Omega.{u}) :
    (doubletonSubset P Q).Holds ↔ Q = P ∨ Q = Omega.true := by
  simp only [doubletonSubset, Omega.holds_ofType, MereOr.nonempty_iff]
  refine ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.elim fun e ↦ Or.inl (Omega.carrierEquivEquivEq Q P e).down)
      (fun h₂ ↦ h₂.elim fun e ↦ Or.inr (Omega.carrierEquivEquivEq Q Omega.true e).down), ?_⟩
  rintro (rfl | rfl)
  · exact Or.inl ⟨Equiv.refl _⟩
  · exact Or.inr ⟨Equiv.refl _⟩

/-- Surjection $\mathsf{1}_{\mathcal{V}} + \mathsf{1}_{\mathcal{V}} \twoheadrightarrow
\mathbb{T}(S_P)$ sending $\mathrm{inl}(\star) \mapsto P$ and
$\mathrm{inr}(\star) \mapsto \mathsf{1}_{\mathcal{U}}$. -/
def doubletonCover.{v, u} (P : Omega.{u}) :
    PUnit.{v + 1} ⊕ PUnit.{v + 1} → TotalSpace (doubletonSubset P)
  | Sum.inl _ => TotalSpace.mkOfHolds P ((holds_doubletonSubset P P).mpr (Or.inl rfl))
  | Sum.inr _ =>
    TotalSpace.mkOfHolds Omega.true ((holds_doubletonSubset P Omega.true).mpr (Or.inr rfl))

/-- The doubleton subset $S_P : \Omega_{\mathcal{U}} \to \Omega_{\mathcal{U}}$ is
$\mathcal{V}$-covered for every universe $\mathcal{V}$. -/
theorem doubletonSubset_isCovered.{v, u} (P : Omega.{u}) :
    IsCoveredSubset.{v, u, u + 1} (doubletonSubset P) := by
  rw [isCoveredSubset_iff_exists_surjective]
  refine ⟨PUnit.{v + 1} ⊕ PUnit.{v + 1}, doubletonCover.{v, u} P, fun ⟨Q, hQ⟩ ↦ ?_⟩
  rcases (holds_doubletonSubset P Q).mp hQ.down.down with rfl | rfl
  · exact ⟨Sum.inl PUnit.unit, TotalSpace.ext rfl⟩
  · exact ⟨Sum.inr PUnit.unit, TotalSpace.ext rfl⟩

/-- The total space $\mathbb{T}(S_P)$ is a subsingleton if and only if $P$ holds. -/
theorem subsingleton_totalSpace_doubletonSubset_iff.{u} (P : Omega.{u}) :
    Subsingleton (TotalSpace (doubletonSubset P)) ↔ P.Holds := by
  constructor
  · intro hSub
    exact (Omega.eq_true_iff P).mp (congrArg Sigma.fst
      (hSub.allEq (doubletonCover.{0} P (Sum.inl PUnit.unit))
        (doubletonCover.{0} P (Sum.inr PUnit.unit))))
  · intro hP
    have hPTrue : P = Omega.true := (Omega.eq_true_iff P).mpr hP
    refine ⟨fun a b ↦ TotalSpace.ext ?_⟩
    rcases (holds_doubletonSubset P a.1).mp a.2.down.down with ha | ha <;>
    rcases (holds_doubletonSubset P b.1).mp b.2.down.down with hb | hb
    · exact ha.trans hb.symm
    · exact ha.trans (hPTrue.trans hb.symm)
    · exact ha.trans (hPTrue.symm.trans hb.symm)
    · exact ha.trans hb.symm

/-- Constructively, if $\mathbb{T}(S_P)$ is $\mathcal{V}$-small, then $P.\mathrm{Carrier}$ is
$\mathcal{V}$-small. -/
def smallType_omegaCarrier_of_doubleton_small.{v, u} (P : Omega.{u})
    (w : SmallType.{v, u + 1} (TotalSpace (doubletonSubset P))) : SmallType.{v, u} P.Carrier :=
  have : Subsingleton (∀ y₁ y₂ : w.1, PLift (y₁ = y₂)) :=
    ⟨fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩
  SmallType.ofSubsingletonIff (∀ y₁ y₂ : w.1, PLift (y₁ = y₂))
    (fun hSub ↦
      have hTSub : Subsingleton (TotalSpace (doubletonSubset P)) :=
        ⟨fun a b ↦ by simpa using congrArg w.2 (hSub (w.2.symm a) (w.2.symm b)).down⟩
      Omega.toCarrier ((subsingleton_totalSpace_doubletonSubset_iff P).mp hTSub))
    (fun hp y₁ y₂ ↦
      ⟨w.2.injective (((subsingleton_totalSpace_doubletonSubset_iff P).mpr hp.down.down).allEq
        (w.2 y₁) (w.2 y₂))⟩)

/-- Type-level propositional resizing on $\Omega_{\mathcal{U}}$ from $\mathcal{V}$-smallness of
all $\mathcal{V}$-covered subsets of $\Omega_{\mathcal{U}}$. -/
def smallType_omegaCarrier_of_covered_small_totalSpace.{v, u}
    (h : ∀ S : Omega.{u} → Omega.{u},
      IsCoveredSubset.{v, u, u + 1} S → SmallType.{v, u + 1} (TotalSpace S))
    (P : Omega.{u}) : SmallType.{v, u} P.Carrier :=
  smallType_omegaCarrier_of_doubleton_small P
    (h (doubletonSubset P) (doubletonSubset_isCovered.{v, u} P))

/-- If every $\mathcal{V}$-covered subset $S : \Omega_{\mathcal{U}} \to \Omega_{\mathcal{U}}$
has a $\mathcal{V}$-small total space, then
$\mathrm{Propositional\text{-}Resizing}_{\mathcal{U},\mathcal{V}}$ holds. -/
theorem propositionalResizing_of_covered_small_totalSpace.{v, u}
    (h : ∀ S : Omega.{u} → Omega.{u},
      IsCoveredSubset.{v, u, u + 1} S → Small.{v} (TotalSpace S)) :
    PropositionalResizing.{v, u} := by
  intro P _
  obtain ⟨w⟩ := (nonempty_smallType_iff_small _).mpr
    (h (doubletonSubset (Omega.ofType P)) (doubletonSubset_isCovered.{v, u} (Omega.ofType P)))
  have : Small.{v} (Omega.ofType P).Carrier :=
    (nonempty_smallType_iff_small _).mp
      ⟨smallType_omegaCarrier_of_doubleton_small (Omega.ofType P) w⟩
  exact small_map (Omega.equivCarrierOfType P)

private theorem image_small_of_covered_small.{v, u, w} {X : Type u}
    (loc : LocallySmall.{v, u} X)
    (hCovSmall : ∀ S : X → Omega.{v}, IsCoveredSubset.{v, v, u} S → IsSmallSubset.{v, v, u} S)
    (I : Type (max v w)) (f : I → X) (hISmall : Small.{v} I) : Small.{v} (MapImage f) := by
  obtain ⟨⟨I', e⟩⟩ := (nonempty_smallType_iff_small I).mpr hISmall
  let S : X → Omega.{v} := fun x ↦ Omega.ofType (MereExists fun i : I' ↦ (loc (f (e i)) x).1)
  have hSHolds : ∀ x : X, (S x).Holds ↔ ∃ i : I', f (e i) = x := by
    intro x
    simp only [S, Omega.holds_ofType, MereExists.nonempty_iff]
    exact ⟨fun ⟨i, ⟨h⟩⟩ ↦ ⟨i, ((loc (f (e i)) x).2 h).down.down⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, ⟨(loc (f (e i)) x).2.symm ⟨⟨hi⟩⟩⟩⟩⟩
  have hSCov : IsCoveredSubset.{v, v, u} S := by
    rw [isCoveredSubset_iff_exists_surjective]
    refine ⟨I', fun i ↦ TotalSpace.mkOfHolds (f (e i)) ((hSHolds _).mpr ⟨i, rfl⟩), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := (hSHolds x).mp hx.down.down
    exact ⟨i, TotalSpace.ext hi⟩
  have hSSmall : Small.{v} (TotalSpace S) := hCovSmall S hSCov
  let eqv : MapImage f ≃ TotalSpace S :=
    { toFun := fun p ↦
        TotalSpace.mkOfHolds p.1 <|
          Quot.inductionOn p.2 fun s ↦
            (hSHolds p.1).mpr ⟨e.symm s.1, by rw [Equiv.apply_symm_apply, s.2]⟩
      invFun := fun q ↦
        ⟨q.1, Trunc.mk ⟨e ((hSHolds q.1).mp q.2.down.down).choose,
          ((hSHolds q.1).mp q.2.down.down).choose_spec⟩⟩
      left_inv := fun _ ↦ MapImage.ext rfl
      right_inv := fun _ ↦ TotalSpace.ext rfl }
  exact @small_map _ _ hSSmall eqv

private theorem covered_small_of_image_small.{v, u, w} {X : Type u}
    (loc : LocallySmall.{v, u} X)
    (hImg : ∀ (I : Type (max v w)) (f : I → X), Small.{v} I → Small.{v} (MapImage f))
    (S : X → Omega.{v}) (hSCov : IsCoveredSubset.{v, v, u} S) : IsSmallSubset.{v, v, u} S := by
  obtain ⟨I', e, he⟩ := (isCoveredSubset_iff_exists_surjective S).mp hSCov
  let S' : X → Omega.{v} := fun x ↦ Omega.ofType (MereExists fun i : I' ↦ (loc x (e i).1).1)
  have hS'Holds : ∀ x : X, (S' x).Holds ↔ ∃ i : I', x = (e i).1 := by
    intro x
    simp only [S', Omega.holds_ofType, MereExists.nonempty_iff]
    exact ⟨fun ⟨i, ⟨h⟩⟩ ↦ ⟨i, ((loc x (e i).1).2 h).down.down⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, ⟨(loc x (e i).1).2.symm ⟨⟨hi⟩⟩⟩⟩⟩
  have hSHolds : ∀ x : X, (S x).Holds ↔ ∃ i : I', x = (e i).1 := by
    intro x
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ (e i).2.down.down⟩
    obtain ⟨i, hi⟩ := he (TotalSpace.mkOfHolds x hx)
    exact ⟨i, (congrArg Sigma.fst hi).symm⟩
  have hSS' : S = S' := funext fun x ↦ Omega.ext ((hSHolds x).trans (hS'Holds x).symm)
  let g : ULift.{w, v} I' → X := fun j ↦ (e j.down).1
  have hSmallJ : Small.{v} (ULift.{w, v} I') := Small.mk' Equiv.ulift
  have hImgSmall : Small.{v} (MapImage g) := hImg (ULift.{w, v} I') g hSmallJ
  let eqv' : TotalSpace S' ≃ MapImage g :=
    { toFun := fun q ↦
        ⟨q.1, Trunc.mk ⟨ULift.up ((hS'Holds q.1).mp q.2.down.down).choose,
          ((hS'Holds q.1).mp q.2.down.down).choose_spec.symm⟩⟩
      invFun := fun p ↦
        TotalSpace.mkOfHolds p.1 <|
          Quot.inductionOn p.2 fun s ↦
            (hS'Holds p.1).mpr ⟨s.1.down, s.2.symm⟩
      left_inv := fun _ ↦ TotalSpace.ext rfl
      right_inv := fun _ ↦ MapImage.ext rfl }
  dsimp only [IsSmallSubset]
  rw [hSS']
  exact @small_map _ _ hImgSmall eqv'

/-- For a locally $\mathcal{V}$-small set $X : \mathcal{U}$, every $\mathcal{V}$-covered
$\mathcal{V}$-valued subset of $X$ is $\mathcal{V}$-small if and only if the image of every map
$f : I \to X$ with $\mathcal{V}$-small domain $I : \mathcal{V} \sqcup \mathcal{W}$ is
$\mathcal{V}$-small. -/
theorem covered_small_iff_image_small_of_isLocallySmall.{v, u, w} {X : Type u}
    (hX : IsLocallySmall.{v, u} X) :
    (∀ S : X → Omega.{v}, IsCoveredSubset.{v, v, u} S → IsSmallSubset.{v, v, u} S) ↔
      (∀ (I : Type (max v w)) (f : I → X), Small.{v} I → Small.{v} (MapImage f)) :=
  let loc : LocallySmall.{v, u} X := fun x y ↦
    ((nonempty_smallType_iff_small _).mpr (hX x y)).some
  ⟨image_small_of_covered_small loc, covered_small_of_image_small loc⟩

/-- Single-universe specialization ($w = v$) of `covered_small_iff_image_small_of_isLocallySmall`:
for a locally $\mathcal{V}$-small set $X : \mathcal{U}$, every $\mathcal{V}$-covered
$\mathcal{V}$-valued subset of $X$ is $\mathcal{V}$-small iff every map $f : I \to X$ with
$I : \mathcal{V}$ has $\mathcal{V}$-small image. -/
theorem covered_small_iff_image_small_same_of_isLocallySmall.{v, u} {X : Type u}
    (hX : IsLocallySmall.{v, u} X) :
    (∀ S : X → Omega.{v}, IsCoveredSubset.{v, v, u} S → IsSmallSubset.{v, v, u} S) ↔
      (∀ (I : Type v) (f : I → X), Small.{v} (MapImage f)) :=
  (covered_small_iff_image_small_of_isLocallySmall.{v, u, v} hX).trans
    ⟨fun h I f ↦ h I f (Small.mk' (Equiv.refl I)), fun h I f _ ↦ h I f⟩

/-! ### Equivalence Between Covered Subsets and Small Families -/

/-- Two pairs $(S, e)$ and $(S', e')$ of a subset and a map into its total space are equal when
$S = S'$ and $\mathrm{fst} \circ e \sim \mathrm{fst} \circ e'$. -/
theorem subsetCover_eq_of_subset_eq.{v, t, u} {X : Type u} {I : Type v}
    {S S' : X → Omega.{t}} {e : I → TotalSpace S} {e' : I → TotalSpace S'}
    (hS : S = S') (hFst : ∀ i : I, (e i).1 = (e' i).1) :
    (⟨S, e⟩ : Σ T : X → Omega.{t}, I → TotalSpace T) = ⟨S', e'⟩ := by
  cases hS; congr 1; funext i; exact TotalSpace.ext (hFst i)

/-- Two $\mathcal{V}$-covered subsets with the same index type $I$ are equal when their subsets
coincide and their covering maps agree after projecting to $X$. -/
theorem coveredSubset_eq_of_subset_eq.{v, t, u} {X : Type u} {I : Type v}
    {S S' : X → Omega.{t}} {e : I → TotalSpace S} {e' : I → TotalSpace S'}
    {he : IsHoTTSurjection e} {he' : IsHoTTSurjection e'}
    (hS : S = S') (hFst : ∀ i : I, (e i).1 = (e' i).1) :
    (⟨S, I, e, he⟩ : CoveredSubset.{v, t, u} X) = ⟨S', I, e', he'⟩ := by
  cases hS
  have heEq : e = e' := funext fun i ↦ TotalSpace.ext (hFst i)
  cases heEq
  exact congrArg (CoveredSubset.mk S I e) (Subsingleton.elim he he')

/-- Map a $\mathcal{V}$-indexed family $(I, \alpha)$ in $X$ to its $\mathcal{V}$-covered image
subset $x \mapsto \exists_{i : I}\,(x = \alpha(i))$. -/
noncomputable def familyToCoveredSubset.{v, u} {X : Type u} (F : Σ I : Type v, I → X) :
    CoveredSubset.{v, max u v, u} X :=
  ⟨familyImageSubset F.2, F.1, familyImageCover F.2,
    isHoTTSurjection_of_surjective (familyImageCover_surjective F.2)⟩

/-- Exact equivalence between $\mathcal{V}$-covered subsets
$X \to \Omega_{\mathcal{U} \sqcup \mathcal{V}}$ and $\mathcal{V}$-indexed families $I \to X$. -/
noncomputable def coveredSubsetEquivFamily.{v, u} (X : Type u) :
    CoveredSubset.{v, max u v, u} X ≃ (Σ I : Type v, I → X) where
  toFun C := ⟨C.index, Sigma.fst ∘ C.cover⟩
  invFun := familyToCoveredSubset
  left_inv C := by
    rcases C with ⟨S, I, e, he⟩
    refine coveredSubset_eq_of_subset_eq ?_ (fun _ ↦ rfl)
    funext x; apply Omega.ext; rw [holds_familyImageSubset]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2.down.down, fun hx ↦ ?_⟩
    exact Quot.inductionOn (he (TotalSpace.mkOfHolds x hx)) fun ⟨i, hi⟩ ↦
      ⟨i, (congrArg Sigma.fst hi).symm⟩
  right_inv _ := rfl

/-- The elements of a $\mathcal{V}$-covered subset equal `Set.range (Sigma.fst ∘ cover)`. -/
theorem subsetSet_eq_range_of_coveredSubset.{v, t, u} {X : Type u}
    (C : CoveredSubset.{v, t, u} X) :
    { x : X | (C.subset x).Holds } = Set.range (Sigma.fst ∘ C.cover) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ (C.cover i).2.down.down⟩
  exact Quot.inductionOn (C.isSurjective (TotalSpace.mkOfHolds x hx)) fun ⟨i, hi⟩ ↦
    ⟨i, congrArg Sigma.fst hi⟩

/-- The elements of `familyImageSubset α` coincide with `Set.range α`. -/
theorem subsetSet_familyImageSubset_eq_range.{v, u} {X : Type u} {I : Type v} (α : I → X) :
    { x : X | (familyImageSubset α x).Holds } = Set.range α := by
  ext x; simp only [Set.mem_ofPred_eq, holds_familyImageSubset, Set.mem_range, eq_comm]

/-- A poset $X : \mathcal{U}$ has suprema for all $\mathcal{V}$-covered $\mathcal{T}$-valued
subsets. -/
def HasCoveredSubsetSuprema.{v, t, u} (X : Type u) [PartialOrder X] : Prop :=
  ∀ S : X → Omega.{t}, IsCoveredSubset.{v, t, u} S → ∃ s : X, IsLUB { x : X | (S x).Holds } s

/-- A poset $X : \mathcal{U}$ has suprema for all $\mathcal{V}$-indexed families $I \to X$. -/
def HasFamilySuprema.{v, u} (X : Type u) [PartialOrder X] : Prop :=
  ∀ {I : Type v} (α : I → X), ∃ s : X, IsLUB (Set.range α) s

/-- A poset $X : \mathcal{U}$ has suprema for all $\mathcal{V}$-covered subsets
$X \to \Omega_{\mathcal{U} \sqcup \mathcal{V}}$ if and only if $X$ has suprema for all
$\mathcal{V}$-indexed families $I \to X$. -/
theorem hasCoveredSubsetSuprema_iff_hasFamilySuprema.{v, u} (X : Type u) [PartialOrder X] :
    HasCoveredSubsetSuprema.{v, max u v, u} X ↔ HasFamilySuprema.{v, u} X := by
  constructor
  · intro hCov I α
    obtain ⟨s, hs⟩ := hCov (familyImageSubset α) (familyToCoveredSubset ⟨I, α⟩).isCovered
    exact ⟨s, subsetSet_familyImageSubset_eq_range α ▸ hs⟩
  · intro hFam S ⟨I, e, ⟨he⟩⟩
    let C : CoveredSubset.{v, max u v, u} X := ⟨S, I, e, he⟩
    obtain ⟨s, hs⟩ := hFam (Sigma.fst ∘ C.cover)
    exact ⟨s, (subsetSet_eq_range_of_coveredSubset C).symm ▸ hs⟩

/-- Variant of `isLeastFixpoint_iterateSubset_sup` requiring only suprema of directed
$\mathcal{U}_0$-covered $\mathcal{U}$-valued subsets. -/
theorem isLeastFixpoint_iterateSubset_sup_of_directed.{u} {X : Type u} [PartialOrder X]
    (hSup : ∀ S : X → Omega.{u},
      IsCoveredSubset.{0, u, u} S →
      IsDirectedFamily (Sigma.fst : TotalSpace S → X) →
      ∃ s : X, IsLUB { x : X | (S x).Holds } s)
    {f : X → X} (hf : IsScottContinuous.{0} f) {bot : X} (hBot : ∀ x : X, bot ≤ x) :
    IsCoveredSubset.{0, u, u} (iterateSubset f bot) ∧
      IsDirectedFamily (Sigma.fst : TotalSpace (iterateSubset f bot) → X) ∧
      ∃ s : X, IsLUB { x : X | (iterateSubset f bot x).Holds } s ∧
        f s = s ∧ ∀ x : X, f x = x → s ≤ x := by
  have hCov : IsCoveredSubset.{0, u, u} (iterateSubset f bot) :=
    iterateSubset_isCoveredZero f bot
  have hDir : IsDirectedFamily (Sigma.fst : TotalSpace (iterateSubset f bot) → X) :=
    iterateTotalSpace_isDirected hf.1 (hBot (f bot))
  obtain ⟨s, hs⟩ := hSup (iterateSubset f bot) hCov hDir
  have hsRange : IsLUB (Set.range (fun n : ℕ ↦ f^[n] bot)) s :=
    subsetSet_familyImageSubset_eq_range (fun n : ℕ ↦ f^[n] bot) ▸ hs
  exact ⟨hCov, hDir, s, hs, isLeastFixpoint_of_isLUB_iterate hf hBot hsRange⟩

/-- If a poset $X : \mathcal{U}$ has suprema for all $\mathcal{U}_0$-covered
$\mathcal{U}$-valued subsets and a least element $\bot : X$, then for any
$\mathcal{U}_0$-Scott-continuous $f : X \to X$, the iterate subset `iterateSubset f bot` is
$\mathcal{U}_0$-covered and directed and its supremum in $X$ is the least fixed point of $f$. -/
theorem isLeastFixpoint_iterateSubset_sup.{u} {X : Type u} [PartialOrder X]
    (hSup : HasCoveredSubsetSuprema.{0, u, u} X)
    {f : X → X} (hf : IsScottContinuous.{0} f) {bot : X} (hBot : ∀ x : X, bot ≤ x) :
    IsCoveredSubset.{0, u, u} (iterateSubset f bot) ∧
      IsDirectedFamily (Sigma.fst : TotalSpace (iterateSubset f bot) → X) ∧
      ∃ s : X, IsLUB { x : X | (iterateSubset f bot x).Holds } s ∧
        f s = s ∧ ∀ x : X, f x = x → s ≤ x :=
  isLeastFixpoint_iterateSubset_sup_of_directed (fun S hCov _ ↦ hSup S hCov) hf hBot

/-! ### Impredicative Comparison of Subset and Family Completeness -/

/-- A poset $X : \mathcal{U}$ has suprema for all $\mathcal{T}$-valued subsets with
$\mathcal{V}$-small total spaces. -/
def HasSmallTotalSpaceSubsetSuprema.{v, t, u} (X : Type u) [PartialOrder X] : Prop :=
  ∀ S : X → Omega.{t}, Small.{v} (TotalSpace S) → ∃ s : X, IsLUB { x : X | (S x).Holds } s

/-- Predicatively lift $P : \Omega_{\mathcal{U}}$ to $\Omega_{\mathcal{U} \sqcup \mathcal{T}}$. -/
def Omega.lift.{t, u} (P : Omega.{u}) : Omega.{max u t} :=
  Omega.ofType (ULift.{t, u} P.Carrier)

@[simp]
lemma Omega.holds_lift.{t, u} (P : Omega.{u}) : (Omega.lift.{t, u} P).Holds ↔ P.Holds :=
  ⟨fun ⟨⟨h⟩⟩ ↦ h.down.down, fun h ↦ ⟨⟨⟨⟨h⟩⟩⟩⟩⟩

/-- Predicatively resize $P : \Omega_{\mathcal{U}}$ to $\Omega_{\mathcal{T}}$ using a
$\mathcal{U}_0$-smallness witness for $\Omega_{\mathcal{U}}$. -/
def Omega.resizeTo.{t, u} (hOmega : SmallType.{0, u + 1} Omega.{u}) (P : Omega.{u}) : Omega.{t} :=
  let w := smallType_omegaCarrier_of_omegaSmall hOmega P
  have : Subsingleton w.1 := w.2.subsingleton
  Omega.ofType (ULift.{t, 0} w.1)

@[simp]
lemma Omega.holds_resizeTo.{t, u} (hOmega : SmallType.{0, u + 1} Omega.{u}) (P : Omega.{u}) :
    (Omega.resizeTo.{t, u} hOmega P).Holds ↔ P.Holds :=
  ⟨fun ⟨⟨a⟩⟩ ↦ ((smallType_omegaCarrier_of_omegaSmall hOmega P).2 a).down.down,
   fun hp ↦ ⟨⟨(smallType_omegaCarrier_of_omegaSmall hOmega P).2.symm ⟨⟨hp⟩⟩⟩⟩⟩

/-- Under a $\mathcal{U}_0$-smallness witness for $\Omega_{\mathcal{T}}$, the total space
$\mathbb{T}(S)$ of any $S : X \to \Omega_{\mathcal{T}}$ ($X : \mathcal{U}$) is constructively
$\mathcal{U}$-small. -/
def totalSpaceSmallType_of_omegaSmallZero.{t, u}
    (hOmega : SmallType.{0, t + 1} Omega.{t}) {X : Type u} (S : X → Omega.{t}) :
    SmallType.{u, max u t} (TotalSpace S) :=
  SmallType.sigma (SmallType.refl X) fun x ↦
    (smallType_omegaCarrier_of_omegaSmall hOmega (S x)).lift.{0, t, u}

private theorem impredicative_comparison_of_transport.{t, u}
    (hResizeT : OmegaResizing.{0, t}) (X : Type u) [PartialOrder X]
    (τ : Omega.{u} → Omega.{t}) (hτ : ∀ P : Omega.{u}, (τ P).Holds ↔ P.Holds) :
    (HasSubsetSuprema.{t, u} X ↔ HasCoveredSubsetSuprema.{u, t, u} X) ∧
    (HasCoveredSubsetSuprema.{u, t, u} X ↔ HasSmallTotalSpaceSubsetSuprema.{u, t, u} X) ∧
    (HasSmallTotalSpaceSubsetSuprema.{u, t, u} X ↔ HasFamilySuprema.{u, u} X) := by
  have hSubSmall : HasSubsetSuprema.{t, u} X ↔ HasSmallTotalSpaceSubsetSuprema.{u, t, u} X := by
    refine ⟨fun h S _ ↦ h S, fun h S ↦ ?_⟩
    obtain ⟨w⟩ := (nonempty_smallType_iff_small Omega.{t}).mpr hResizeT
    exact h S ((nonempty_smallType_iff_small _).mp
      ⟨totalSpaceSmallType_of_omegaSmallZero.{t, u} w S⟩)
  have hCovSmall :
      HasCoveredSubsetSuprema.{u, t, u} X ↔ HasSmallTotalSpaceSubsetSuprema.{u, t, u} X :=
    ⟨fun hCov S hSmall ↦ hCov S (isCoveredSubset_of_small_totalSpace S hSmall),
     fun hSmallSup S _ ↦ hSubSmall.mpr hSmallSup S⟩
  have hCovFam : HasCoveredSubsetSuprema.{u, t, u} X ↔ HasFamilySuprema.{u, u} X := by
    constructor
    · intro hCov I α
      let S : X → Omega.{t} := fun x ↦ τ (familyImageSubset α x)
      have hSet : { x : X | (S x).Holds } = Set.range α := by
        ext x; simp only [S, Set.mem_ofPred_eq, hτ, holds_familyImageSubset, Set.mem_range, eq_comm]
      have hSCov : IsCoveredSubset.{u, t, u} S := by
        rw [isCoveredSubset_iff_exists_surjective]
        refine ⟨I, fun i ↦ TotalSpace.mkOfHolds (α i) ((hτ _).mpr
          ((holds_familyImageSubset α _).mpr ⟨i, rfl⟩)), fun ⟨x, hx⟩ ↦ ?_⟩
        obtain ⟨i, rfl⟩ : x ∈ Set.range α := hSet ▸ hx.down.down
        exact ⟨i, TotalSpace.ext rfl⟩
      obtain ⟨s, hs⟩ := hCov S hSCov
      exact ⟨s, hSet ▸ hs⟩
    · intro hFam S ⟨I, e, ⟨he⟩⟩
      let C : CoveredSubset.{u, t, u} X := ⟨S, I, e, he⟩
      obtain ⟨s, hs⟩ := hFam (Sigma.fst ∘ C.cover)
      exact ⟨s, (subsetSet_eq_range_of_coveredSubset C).symm ▸ hs⟩
  exact ⟨hSubSmall.trans hCovSmall.symm, hCovSmall, hCovSmall.symm.trans hCovFam⟩

/-- Assuming $\Omega\text{-}\mathrm{Resizing}_{\mathcal{T},\mathcal{U}_0}$ and
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{U}_0}$, completeness of a poset
$X : \mathcal{U}$ for all $\mathcal{T}$-valued subsets, all $\mathcal{U}$-covered
$\mathcal{T}$-valued subsets, all $\mathcal{T}$-valued subsets with $\mathcal{U}$-small total
spaces, and all $\mathcal{U}$-indexed families are all equivalent. -/
theorem impredicative_comparison.{t, u}
    (hResizeT : OmegaResizing.{0, t}) (hResizeU : OmegaResizing.{0, u})
    (X : Type u) [PartialOrder X] :
    (HasSubsetSuprema.{t, u} X ↔ HasCoveredSubsetSuprema.{u, t, u} X) ∧
    (HasCoveredSubsetSuprema.{u, t, u} X ↔ HasSmallTotalSpaceSubsetSuprema.{u, t, u} X) ∧
    (HasSmallTotalSpaceSubsetSuprema.{u, t, u} X ↔ HasFamilySuprema.{u, u} X) := by
  obtain ⟨wU⟩ := (nonempty_smallType_iff_small Omega.{u}).mpr hResizeU
  exact impredicative_comparison_of_transport hResizeT X
    (Omega.resizeTo.{t, u} wU) (Omega.holds_resizeTo.{t, u} wU)

/-- At subset universe $\mathcal{U} \sqcup \mathcal{T}$, a single hypothesis
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{U} \sqcup \mathcal{T},\mathcal{U}_0}$ suffices for
the four-way equivalence of subset and family completeness on $X : \mathcal{U}$. -/
theorem impredicative_comparison_max.{t, u}
    (hResize : OmegaResizing.{0, max u t}) (X : Type u) [PartialOrder X] :
    (HasSubsetSuprema.{max u t, u} X ↔ HasCoveredSubsetSuprema.{u, max u t, u} X) ∧
    (HasCoveredSubsetSuprema.{u, max u t, u} X ↔
      HasSmallTotalSpaceSubsetSuprema.{u, max u t, u} X) ∧
    (HasSmallTotalSpaceSubsetSuprema.{u, max u t, u} X ↔ HasFamilySuprema.{u, u} X) :=
  impredicative_comparison_of_transport hResize X Omega.lift.{t, u} Omega.holds_lift.{t, u}

/-- Uniform-universe variant of `impredicative_comparison`: assuming
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{T},\mathcal{U}_0}$ and
$\Omega\text{-}\mathrm{Resizing}_{\mathcal{U},\mathcal{U}_0}$, completeness of $X : \mathcal{U}$
for all $\mathcal{T}$-valued subsets is equivalent to completeness for all $\mathcal{U}$-covered
$\mathcal{U}$-valued subsets, all $\mathcal{U}$-small $\mathcal{U}$-valued subsets, and all
$\mathcal{U}$-indexed families. -/
theorem impredicative_comparison_uniform.{t, u}
    (hResizeT : OmegaResizing.{0, t}) (hResizeU : OmegaResizing.{0, u})
    (X : Type u) [PartialOrder X] :
    (HasSubsetSuprema.{t, u} X ↔ HasCoveredSubsetSuprema.{u, u, u} X) ∧
    (HasCoveredSubsetSuprema.{u, u, u} X ↔ HasSmallTotalSpaceSubsetSuprema.{u, u, u} X) ∧
    (HasSmallTotalSpaceSubsetSuprema.{u, u, u} X ↔ HasFamilySuprema.{u, u} X) := by
  have hTU := impredicative_comparison.{t, u} hResizeT hResizeU X
  have hUU := impredicative_comparison.{u, u} hResizeU hResizeU X
  have hSubFam : HasSubsetSuprema.{t, u} X ↔ HasFamilySuprema.{u, u} X :=
    hTU.1.trans (hTU.2.1.trans hTU.2.2)
  have hCovFam : HasCoveredSubsetSuprema.{u, u, u} X ↔ HasFamilySuprema.{u, u} X :=
    hasCoveredSubsetSuprema_iff_hasFamilySuprema.{u, u} X
  exact ⟨hSubFam.trans hCovFam.symm, hUU.2.1, hUU.2.2⟩

/-- Having suprema for all $(\mathcal{V} \sqcup \mathcal{U})$-indexed families implies having
suprema for all $\mathcal{V}$-indexed families (in particular, $\mathcal{U}$-family completeness
gives $\mathcal{V}$-family completeness whenever $\mathcal{V} \sqcup \mathcal{U} = \mathcal{U}$). -/
theorem hasFamilySuprema_of_le_universe.{v, u} (X : Type u) [PartialOrder X]
    (h : HasFamilySuprema.{max v u, u} X) : HasFamilySuprema.{v, u} X := by
  intro I α
  obtain ⟨s, hs⟩ := h (fun i : ULift.{u, v} I ↦ α i.down)
  have hRange : Set.range (fun i : ULift.{u, v} I ↦ α i.down) = Set.range α := by
    ext x; exact ⟨fun ⟨⟨i⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i⟩, hi⟩⟩
  exact ⟨s, hRange ▸ hs⟩

end Papers.arxiv_2111_00482

end
