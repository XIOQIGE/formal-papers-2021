module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Chaira, Samih Lazaiz, "Best proximity
   points in ultrametric spaces", arXiv:2104.06748, https://arxiv.org/abs/2104.06748. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Topology.FixedPoint.BestProximity
public import PaperLib.Topology.FixedPoint.Edelstein
public import TauCeti.Topology.MetricSpace.SphericallyComplete

/-!
# Definitions and Preliminaries for Best Proximity Points in Ultrametric Spaces

This module formalizes the definitions and basic structural equivalences from Section 1
("Introduction and preliminaries") and Section 3 ("Concluding remarks") of Karim Chaira and
Samih Lazaiz, *Best proximity points in ultrametric spaces* (`arXiv:2104.06748v1`), built on
canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Main declarations

- `Papers.arxiv_2104_06748.IsBestApproximation`: best approximation to $x \in M$ in
  $A \subseteq M$ via `NormedSpace.metricProjSet`.
- `Papers.arxiv_2104_06748.IsProximinalPair`: pair $(A, B)$ of nonempty proximinal subsets of $M$
  via `NormedSpace.IsProximinal`.
- `Papers.arxiv_2104_06748.IsBestProximityPair`: ordered pair $(x, y) \in A_0 \times B_0$
  attaining $\mathrm{dist}(A, B)$ via `Metric.proximalSubset` and `Metric.setInfDist`.
- `Papers.arxiv_2104_06748.IsNoncyclicMap`, `Papers.arxiv_2104_06748.IsCyclicMap`,
  `Papers.arxiv_2104_06748.Question1Statement`, `Papers.arxiv_2104_06748.Question2Statement`:
  noncyclic and cyclic mappings and the formal statements of the two motivating questions.
- `Papers.arxiv_2104_06748.IsSphericallyCompletePair`: pair $(A, B)$ of nonempty spherically
  complete subspaces via `TauCeti.SphericallyCompleteSpace`.
- `Papers.arxiv_2104_06748.IsMinimalInvariantBall` and
  `Papers.arxiv_2104_06748.IsMinimalInvariantBallOn`: minimal $T$-invariant closed balls on the
  ambient space and on a subspace.
- `Papers.arxiv_2104_06748.IsNonexpansive`, `Papers.arxiv_2104_06748.IsNonexpansiveOn`,
  `Papers.arxiv_2104_06748.IsStrictlyContractive`,
  `Papers.arxiv_2104_06748.IsStrictlyContractiveOn`,
  `Papers.arxiv_2104_06748.IsStrictlyContractiveOnOrbit`,
  `Papers.arxiv_2104_06748.IsStrictlyContractiveOnOrbitOn`,
  `Papers.arxiv_2104_06748.HasWeakRegularProperty`, and
  `Papers.arxiv_2104_06748.HasWeakRegularPropertyOn`: contractivity and regularity classes on
  ultrametric spaces and their implications.

## Source correspondence

- Definition 1.1 (`main.tex`, lines 78–82): `NormedSpace.IsProximinal`,
  `Papers.arxiv_2104_06748.IsBestApproximation`, `Papers.arxiv_2104_06748.IsProximinalPair`.
- Definition 1.2 (`main.tex`, lines 94–100): `Metric.proximalSubset`, `Metric.setInfDist`,
  `Papers.arxiv_2104_06748.IsBestProximityPair`.
- Question 1.3 (`main.tex`, lines 104–106):
  `Papers.arxiv_2104_06748.Question1Statement`.
- Question 1.4 (`main.tex`, lines 110–113):
  `Papers.arxiv_2104_06748.IsNoncyclicMap`, `Papers.arxiv_2104_06748.Question2Statement`.
- Definition 1.5 (`main.tex`, lines 120–122): `TauCeti.SphericallyCompleteSpace`,
  `Papers.arxiv_2104_06748.IsSphericallyCompletePair`.
- Definition 1.7 (`main.tex`, lines 130–136):
  `Papers.arxiv_2104_06748.IsMinimalInvariantBall`,
  `Papers.arxiv_2104_06748.IsMinimalInvariantBallOn`.
- Definition 1.8 (`main.tex`, lines 140–145): `Papers.arxiv_2104_06748.IsNonexpansive`,
  `Papers.arxiv_2104_06748.IsNonexpansiveOn`.
- Definition 1.10 & Remark (`main.tex`, lines 158–166):
  `Papers.arxiv_2104_06748.IsStrictlyContractive`,
  `Papers.arxiv_2104_06748.IsStrictlyContractiveOn`,
  `Papers.arxiv_2104_06748.IsStrictlyContractiveOnOrbit`,
  `Papers.arxiv_2104_06748.IsStrictlyContractiveOnOrbitOn`,
  `Papers.arxiv_2104_06748.IsStrictlyContractive.isStrictlyContractiveOnOrbit`,
  `Papers.arxiv_2104_06748.IsStrictlyContractiveOn.isStrictlyContractiveOnOrbitOn`.
- Definition 1.11 & Section 2 remarks (`main.tex`, lines 168–172, 437, 444):
  `Papers.arxiv_2104_06748.HasWeakRegularProperty`,
  `Papers.arxiv_2104_06748.HasWeakRegularPropertyOn`,
  `Papers.arxiv_2104_06748.IsNonexpansive.hasWeakRegularProperty_of_limsup_lt`,
  `Papers.arxiv_2104_06748.IsNonexpansiveOn.hasWeakRegularPropertyOn_of_limsup_lt`,
  `Papers.arxiv_2104_06748.IsNonexpansive.hasWeakRegularProperty_of_isStrictlyContractiveOnOrbit`,
  `Papers.arxiv_2104_06748.IsStrictlyContractive.isNonexpansive`.
- Section 3 cyclic mapping definition (`main.tex`, lines 462–464):
  `Papers.arxiv_2104_06748.IsCyclicMap`.

## Formalization Notes

- `IsProximinalPair` and `IsSphericallyCompletePair` include `A.Nonempty` and `B.Nonempty`, matching
  the standing convention in Section 1 (`main.tex`, line 95) and avoiding vacuous spherical
  completeness of `∅`.
- `IsMinimalInvariantBall` and `IsMinimalInvariantBallOn` include `0 ≤ r` because Mathlib's
  `closedBall x r` is empty for `r < 0`.
- `HasWeakRegularProperty` and `HasWeakRegularPropertyOn` include `IsBoundedUnder (· ≤ ·) atTop`
  because Mathlib's real-valued `Filter.limsup` defaults to `0` on unbounded sequences; for
  nonexpansive maps this boundedness holds automatically (`hasWeakRegularProperty_of_limsup_lt`).
-/

public section

namespace Papers.arxiv_2104_06748

open Filter Function Metric NormedSpace Set TauCeti

variable {M : Type*} [PseudoMetricSpace M]

/-! ### Proximinal sets, best approximations, and proximinal pairs (`main.tex`, lines 78–82) -/

/-- A point $a_0 \in A$ is a *best approximation* to $x \in M$ in $A$ if
$d(x, a_0) = \mathrm{dist}(x, A) = \inf \{d(x, z) : z \in A\}$, i.e.,
$a_0 \in \mathrm{metricProjSet}(A, x)$. -/
def IsBestApproximation (A : Set M) (x a₀ : M) : Prop :=
  a₀ ∈ metricProjSet A x

/-- Definitional equality for `IsBestApproximation`. -/
theorem isBestApproximation_def (A : Set M) (x a₀ : M) :
    IsBestApproximation A x a₀ = (a₀ ∈ metricProjSet A x) := by
  rfl

/-- Unfolding characterization of `IsBestApproximation` in terms of membership and
`Metric.infDist`. -/
@[simp]
theorem isBestApproximation_iff {A : Set M} {x a₀ : M} :
    IsBestApproximation A x a₀ ↔ a₀ ∈ A ∧ dist x a₀ = infDist x A :=
  mem_metricProjSet_iff

/-- A subset $A \subseteq M$ is proximinal (`NormedSpace.IsProximinal A`) if and only if every
$x \in M$ admits a best approximation $a_0 \in A$. -/
theorem isProximinal_iff_forall_exists_isBestApproximation {A : Set M} :
    IsProximinal A ↔ ∀ x : M, ∃ a₀ : M, IsBestApproximation A x a₀ :=
  Iff.rfl

/-- A pair $(A, B)$ of subsets of $M$ is a *proximinal pair* if $A$ and $B$ are nonempty and both
$A$ and $B$ are proximinal in $M$. -/
def IsProximinalPair (A B : Set M) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ IsProximinal A ∧ IsProximinal B

/-- Definitional equality for `IsProximinalPair`. -/
theorem isProximinalPair_def (A B : Set M) :
    IsProximinalPair A B = (A.Nonempty ∧ B.Nonempty ∧ IsProximinal A ∧ IsProximinal B) := by
  rfl

/-- Logical equivalence unfolding `IsProximinalPair`. -/
@[simp]
theorem isProximinalPair_iff {A B : Set M} :
    IsProximinalPair A B ↔ A.Nonempty ∧ B.Nonempty ∧ IsProximinal A ∧ IsProximinal B :=
  Iff.rfl

/-! ### Best proximity pairs and noncyclic mappings (`main.tex`, lines 94–113) -/

/-- An ordered pair $(x, y) \in A_0 \times B_0$ for which $d(x, y) = \mathrm{dist}(A, B)$ is a
*best proximity pair* for $A$ and $B$, where $A_0 = \mathrm{proximalSubset}(A, B)$ and
$B_0 = \mathrm{proximalSubset}(B, A)$. -/
def IsBestProximityPair (A B : Set M) (p : M × M) : Prop :=
  p.1 ∈ proximalSubset A B ∧ p.2 ∈ proximalSubset B A ∧ dist p.1 p.2 = setInfDist A B

/-- Definitional equality for `IsBestProximityPair`. -/
theorem isBestProximityPair_def (A B : Set M) (p : M × M) :
    IsBestProximityPair A B p =
      (p.1 ∈ proximalSubset A B ∧ p.2 ∈ proximalSubset B A ∧ dist p.1 p.2 = setInfDist A B) := by
  rfl

/-- A pair $(x, y)$ is a best proximity pair for $(A, B)$ if and only if $x \in A$, $y \in B$, and
$d(x, y) = \mathrm{dist}(A, B)$. -/
@[simp]
theorem isBestProximityPair_iff {A B : Set M} {p : M × M} :
    IsBestProximityPair A B p ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ dist p.1 p.2 = setInfDist A B := by
  constructor
  · rintro ⟨hp1, hp2, hdist⟩
    exact ⟨proximalSubset_subset A B hp1, proximalSubset_subset B A hp2, hdist⟩
  · rintro ⟨hp1, hp2, hdist⟩
    exact ⟨mem_proximalSubset_iff.mpr ⟨hp1, p.2, hp2, hdist⟩,
      mem_proximalSubset_symm_iff.mpr ⟨hp2, p.1, hp1, hdist⟩, hdist⟩

/-- The first component of a best proximity pair for $(A, B)$ lies in $A_0$. -/
theorem IsBestProximityPair.fst_mem_proximalSubset {A B : Set M} {p : M × M}
    (hp : IsBestProximityPair A B p) : p.1 ∈ proximalSubset A B :=
  hp.1

/-- The second component of a best proximity pair for $(A, B)$ lies in $B_0$. -/
theorem IsBestProximityPair.snd_mem_proximalSubset {A B : Set M} {p : M × M}
    (hp : IsBestProximityPair A B p) : p.2 ∈ proximalSubset B A :=
  hp.2.1

/-- A mapping $T$ is *noncyclic* on $(A, B)$ if $T(A) \subseteq A$ and $T(B) \subseteq B$. -/
def IsNoncyclicMap (A B : Set M) (T : M → M) : Prop :=
  MapsTo T A A ∧ MapsTo T B B

omit [PseudoMetricSpace M] in
/-- Definitional equality for `IsNoncyclicMap`. -/
theorem isNoncyclicMap_def (A B : Set M) (T : M → M) :
    IsNoncyclicMap A B T = (MapsTo T A A ∧ MapsTo T B B) := by
  rfl

omit [PseudoMetricSpace M] in
/-- Logical equivalence unfolding `IsNoncyclicMap`. -/
@[simp]
theorem isNoncyclicMap_iff {A B : Set M} {T : M → M} :
    IsNoncyclicMap A B T ↔ MapsTo T A A ∧ MapsTo T B B :=
  Iff.rfl

omit [PseudoMetricSpace M] in
/-- A noncyclic mapping on $(A, B)$ maps $A \cup B$ into $A \cup B$. -/
theorem IsNoncyclicMap.mapsTo_union {A B : Set M} {T : M → M} (hT : IsNoncyclicMap A B T) :
    MapsTo T (A ∪ B) (A ∪ B) :=
  hT.1.union_union hT.2

/-- A mapping $T$ is *cyclic* on $(A, B)$ if $T(A) \subseteq B$ and $T(B) \subseteq A$. -/
def IsCyclicMap (A B : Set M) (T : M → M) : Prop :=
  MapsTo T A B ∧ MapsTo T B A

omit [PseudoMetricSpace M] in
/-- Definitional equality for `IsCyclicMap`. -/
theorem isCyclicMap_def (A B : Set M) (T : M → M) :
    IsCyclicMap A B T = (MapsTo T A B ∧ MapsTo T B A) := by
  rfl

omit [PseudoMetricSpace M] in
/-- Logical equivalence unfolding `IsCyclicMap`. -/
@[simp]
theorem isCyclicMap_iff {A B : Set M} {T : M → M} :
    IsCyclicMap A B T ↔ MapsTo T A B ∧ MapsTo T B A :=
  Iff.rfl

/-- Formal statement of the first motivating question for a pair $(A, B)$ in $(M, d)$: there exists
a best proximity pair $(a, b) \in A_0 \times B_0$ and $(A_0, B_0)$ is a proximinal pair. -/
def Question1Statement (A B : Set M) : Prop :=
  (∃ p : M × M, IsBestProximityPair A B p) ∧
    IsProximinalPair (proximalSubset A B) (proximalSubset B A)

/-- Definitional equality for `Question1Statement`. -/
theorem question1Statement_def (A B : Set M) :
    Question1Statement A B =
      ((∃ p : M × M, IsBestProximityPair A B p) ∧
        IsProximinalPair (proximalSubset A B) (proximalSubset B A)) := by
  rfl

/-- Logical equivalence unfolding `Question1Statement`. -/
@[simp]
theorem question1Statement_iff {A B : Set M} :
    Question1Statement A B ↔
      (∃ p : M × M, IsBestProximityPair A B p) ∧
        IsProximinalPair (proximalSubset A B) (proximalSubset B A) :=
  Iff.rfl

/-- Formal statement of the second motivating question for a noncyclic mapping $T$ on $(A, B)$:
there exists an ordered pair $(a, b) \in A \times B$ such that $Ta = a$, $Tb = b$, and
$d(a, b) = \mathrm{dist}(A, B)$. -/
def Question2Statement (A B : Set M) (T : M → M) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, T a = a ∧ T b = b ∧ dist a b = setInfDist A B

/-- Definitional equality for `Question2Statement`. -/
theorem question2Statement_def (A B : Set M) (T : M → M) :
    Question2Statement A B T =
      (∃ a ∈ A, ∃ b ∈ B, T a = a ∧ T b = b ∧ dist a b = setInfDist A B) := by
  rfl

/-- Logical equivalence unfolding `Question2Statement`. -/
@[simp]
theorem question2Statement_iff {A B : Set M} {T : M → M} :
    Question2Statement A B T ↔
      ∃ a ∈ A, ∃ b ∈ B, T a = a ∧ T b = b ∧ dist a b = setInfDist A B :=
  Iff.rfl

/-! ### Spherically complete pairs (`main.tex`, lines 120–122 and 243–245) -/

/-- A pair $(A, B)$ of subsets of $M$ is a *spherically complete pair* if $A$ and $B$ are nonempty
and the subspaces $A$ and $B$ are spherically complete (`TauCeti.SphericallyCompleteSpace`). -/
def IsSphericallyCompletePair (A B : Set M) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ SphericallyCompleteSpace A ∧ SphericallyCompleteSpace B

/-- Definitional equality for `IsSphericallyCompletePair`. -/
theorem isSphericallyCompletePair_def (A B : Set M) :
    IsSphericallyCompletePair A B =
      (A.Nonempty ∧ B.Nonempty ∧ SphericallyCompleteSpace A ∧ SphericallyCompleteSpace B) := by
  rfl

/-- Logical equivalence unfolding `IsSphericallyCompletePair`. -/
@[simp]
theorem isSphericallyCompletePair_iff {A B : Set M} :
    IsSphericallyCompletePair A B ↔
      A.Nonempty ∧ B.Nonempty ∧ SphericallyCompleteSpace A ∧ SphericallyCompleteSpace B :=
  Iff.rfl

/-! ### Minimal $T$-invariant balls (`main.tex`, lines 130–136) -/

/-- A closed ball $B = B(x, r) \subseteq M$ of nonnegative radius $r$ is a *minimal $T$-invariant
ball* if $T(B) \subseteq B$ and $d(y, Ty) = r$ for every $y \in B$. -/
def IsMinimalInvariantBall (T : M → M) (x : M) (r : ℝ) : Prop :=
  0 ≤ r ∧ MapsTo T (closedBall x r) (closedBall x r) ∧ ∀ y ∈ closedBall x r, dist y (T y) = r

/-- Definitional equality for `IsMinimalInvariantBall`. -/
theorem isMinimalInvariantBall_def (T : M → M) (x : M) (r : ℝ) :
    IsMinimalInvariantBall T x r =
      (0 ≤ r ∧ MapsTo T (closedBall x r) (closedBall x r) ∧
        ∀ y ∈ closedBall x r, dist y (T y) = r) := by
  rfl

/-- Logical equivalence unfolding `IsMinimalInvariantBall`. -/
@[simp]
theorem isMinimalInvariantBall_iff {T : M → M} {x : M} {r : ℝ} :
    IsMinimalInvariantBall T x r ↔
      0 ≤ r ∧ MapsTo T (closedBall x r) (closedBall x r) ∧
        ∀ y ∈ closedBall x r, dist y (T y) = r :=
  Iff.rfl

/-- A relative closed ball $A \cap B(x, r)$ centered at $x \in A$ with $r \ge 0$ is a *minimal
$T$-invariant ball in $A$* if $T(A \cap B(x, r)) \subseteq A \cap B(x, r)$ and $d(y, Ty) = r$ for
every $y \in A \cap B(x, r)$. -/
def IsMinimalInvariantBallOn (A : Set M) (T : M → M) (x : M) (r : ℝ) : Prop :=
  x ∈ A ∧ 0 ≤ r ∧ MapsTo T (A ∩ closedBall x r) (A ∩ closedBall x r) ∧
    ∀ y ∈ A ∩ closedBall x r, dist y (T y) = r

/-- Definitional equality for `IsMinimalInvariantBallOn`. -/
theorem isMinimalInvariantBallOn_def (A : Set M) (T : M → M) (x : M) (r : ℝ) :
    IsMinimalInvariantBallOn A T x r =
      (x ∈ A ∧ 0 ≤ r ∧ MapsTo T (A ∩ closedBall x r) (A ∩ closedBall x r) ∧
        ∀ y ∈ A ∩ closedBall x r, dist y (T y) = r) := by
  rfl

/-- Logical equivalence unfolding `IsMinimalInvariantBallOn`. -/
@[simp]
theorem isMinimalInvariantBallOn_iff {A : Set M} {T : M → M} {x : M} {r : ℝ} :
    IsMinimalInvariantBallOn A T x r ↔
      x ∈ A ∧ 0 ≤ r ∧ MapsTo T (A ∩ closedBall x r) (A ∩ closedBall x r) ∧
        ∀ y ∈ A ∩ closedBall x r, dist y (T y) = r :=
  Iff.rfl

/-- On `Set.univ`, `IsMinimalInvariantBallOn` coincides with `IsMinimalInvariantBall`. -/
theorem isMinimalInvariantBallOn_univ_iff {T : M → M} {x : M} {r : ℝ} :
    IsMinimalInvariantBallOn (univ : Set M) T x r ↔ IsMinimalInvariantBall T x r := by
  simp [IsMinimalInvariantBallOn, IsMinimalInvariantBall]

/-- If $T(A) \subseteq A$ and $x \in A$, then $A \cap B(x, r)$ is a minimal $T$-invariant ball in
$A$ if and only if the closed ball $B_A(\langle x, hx\rangle, r)$ in the subspace $A$ is a minimal
invariant ball for the restricted map $T|_A : A \to A$. -/
theorem isMinimalInvariantBallOn_iff_subtype {A : Set M} {T : M → M} (hTA : MapsTo T A A)
    {x : M} (hx : x ∈ A) {r : ℝ} :
    IsMinimalInvariantBallOn A T x r ↔
      IsMinimalInvariantBall (hTA.restrict T A A) ⟨x, hx⟩ r := by
  constructor
  · rintro ⟨_, hr, hmaps, hdist⟩
    refine ⟨hr, ?_, ?_⟩
    · rintro ⟨y, hyA⟩ hyB
      have hy : y ∈ A ∩ closedBall x r := ⟨hyA, hyB⟩
      exact (hmaps hy).2
    · rintro ⟨y, hyA⟩ hyB
      exact hdist y ⟨hyA, hyB⟩
  · rintro ⟨hr, hmaps, hdist⟩
    refine ⟨hx, hr, ?_, ?_⟩
    · rintro y ⟨hyA, hyB⟩
      exact ⟨hTA hyA, hmaps (x := ⟨y, hyA⟩) hyB⟩
    · rintro y ⟨hyA, hyB⟩
      exact hdist ⟨y, hyA⟩ hyB

/-! ### Nonexpansive mappings (`main.tex`, lines 140–145) -/

/-- A mapping $T : M \to M$ is *nonexpansive* if $d(Tx, Ty) \le d(x, y)$ for all $x, y \in M$. -/
def IsNonexpansive (T : M → M) : Prop :=
  ∀ x y : M, dist (T x) (T y) ≤ dist x y

/-- Definitional equality for `IsNonexpansive`. -/
theorem isNonexpansive_def (T : M → M) :
    IsNonexpansive T = ∀ x y : M, dist (T x) (T y) ≤ dist x y := by
  rfl

/-- Logical equivalence unfolding `IsNonexpansive`. -/
@[simp]
theorem isNonexpansive_iff {T : M → M} :
    IsNonexpansive T ↔ ∀ x y : M, dist (T x) (T y) ≤ dist x y :=
  Iff.rfl

/-- A mapping $T : M \to M$ is *nonexpansive on $A \subseteq M$* if $d(Tx, Ty) \le d(x, y)$ for all
$x, y \in A$. -/
def IsNonexpansiveOn (A : Set M) (T : M → M) : Prop :=
  ∀ ⦃x : M⦄, x ∈ A → ∀ ⦃y : M⦄, y ∈ A → dist (T x) (T y) ≤ dist x y

/-- Definitional equality for `IsNonexpansiveOn`. -/
theorem isNonexpansiveOn_def (A : Set M) (T : M → M) :
    IsNonexpansiveOn A T =
      (∀ ⦃x : M⦄, x ∈ A → ∀ ⦃y : M⦄, y ∈ A → dist (T x) (T y) ≤ dist x y) := by
  rfl

/-- Logical equivalence unfolding `IsNonexpansiveOn`. -/
@[simp]
theorem isNonexpansiveOn_iff {A : Set M} {T : M → M} :
    IsNonexpansiveOn A T ↔
      ∀ ⦃x : M⦄, x ∈ A → ∀ ⦃y : M⦄, y ∈ A → dist (T x) (T y) ≤ dist x y :=
  Iff.rfl

/-- Nonexpansiveness on `Set.univ` is equivalent to global nonexpansiveness. -/
theorem isNonexpansiveOn_univ_iff {T : M → M} :
    IsNonexpansiveOn (univ : Set M) T ↔ IsNonexpansive T := by
  simp [IsNonexpansiveOn, IsNonexpansive]

/-- Monotonicity of `IsNonexpansiveOn` with respect to subset inclusion. -/
theorem IsNonexpansiveOn.mono {A B : Set M} {T : M → M} (hAB : A ⊆ B)
    (hT : IsNonexpansiveOn B T) : IsNonexpansiveOn A T :=
  fun _ hx _ hy ↦ hT (hAB hx) (hAB hy)

/-- A globally nonexpansive mapping is nonexpansive on every subset $A \subseteq M$. -/
theorem IsNonexpansive.isNonexpansiveOn {T : M → M} (hT : IsNonexpansive T) (A : Set M) :
    IsNonexpansiveOn A T :=
  fun x _ y _ ↦ hT x y

/-- If $T(A) \subseteq A$, then $T$ is nonexpansive on $A$ if and only if the restricted map
$T|_A : A \to A$ is nonexpansive. -/
theorem isNonexpansiveOn_iff_subtype {A : Set M} {T : M → M} (hTA : MapsTo T A A) :
    IsNonexpansiveOn A T ↔ IsNonexpansive (hTA.restrict T A A) := by
  constructor
  · intro hT ⟨x, hx⟩ ⟨y, hy⟩
    exact hT hx hy
  · intro hT x hx y hy
    exact hT ⟨x, hx⟩ ⟨y, hy⟩

/-- For a nonexpansive mapping $T : M \to M$, the consecutive orbit displacements
$n \mapsto d(T^n x, T^{n+1} x)$ are antitone. -/
theorem IsNonexpansive.antitone_dist_iterate_succ {T : M → M} (hT : IsNonexpansive T) (x : M) :
    Antitone (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  change dist (T^[n + 1] x) (T^[n + 1 + 1] x) ≤ dist (T^[n] x) (T^[n + 1] x)
  rw [Function.iterate_succ_apply' T (n + 1) x, Function.iterate_succ_apply' T n x]
  exact hT (T^[n] x) (T (T^[n] x))

/-! ### Strictly contractive and orbit-contractive mappings (`main.tex`, lines 158–166) -/

/-- A mapping $T : M \to M$ is *strictly contractive* if $d(Tx, Ty) < d(x, y)$ whenever
$x \ne y$. -/
def IsStrictlyContractive (T : M → M) : Prop :=
  ∀ ⦃x y : M⦄, x ≠ y → dist (T x) (T y) < dist x y

/-- Definitional equality for `IsStrictlyContractive`. -/
theorem isStrictlyContractive_def (T : M → M) :
    IsStrictlyContractive T = (∀ ⦃x y : M⦄, x ≠ y → dist (T x) (T y) < dist x y) := by
  rfl

/-- Logical equivalence unfolding `IsStrictlyContractive`. -/
@[simp]
theorem isStrictlyContractive_iff {T : M → M} :
    IsStrictlyContractive T ↔ ∀ ⦃x y : M⦄, x ≠ y → dist (T x) (T y) < dist x y :=
  Iff.rfl

/-- `IsStrictlyContractive` agrees with `IsEdelsteinContractive` from
`PaperLib.Topology.FixedPoint.Edelstein`. -/
theorem isStrictlyContractive_iff_isEdelsteinContractive {T : M → M} :
    IsStrictlyContractive T ↔ IsEdelsteinContractive T :=
  Iff.rfl

/-- A mapping $T : M \to M$ is *strictly contractive on $A \subseteq M$* if $d(Tx, Ty) < d(x, y)$
for all $x, y \in A$ with $x \ne y$. -/
def IsStrictlyContractiveOn (A : Set M) (T : M → M) : Prop :=
  ∀ ⦃x : M⦄, x ∈ A → ∀ ⦃y : M⦄, y ∈ A → x ≠ y → dist (T x) (T y) < dist x y

/-- Definitional equality for `IsStrictlyContractiveOn`. -/
theorem isStrictlyContractiveOn_def (A : Set M) (T : M → M) :
    IsStrictlyContractiveOn A T =
      (∀ ⦃x : M⦄, x ∈ A → ∀ ⦃y : M⦄, y ∈ A → x ≠ y → dist (T x) (T y) < dist x y) := by
  rfl

/-- Logical equivalence unfolding `IsStrictlyContractiveOn`. -/
@[simp]
theorem isStrictlyContractiveOn_iff {A : Set M} {T : M → M} :
    IsStrictlyContractiveOn A T ↔
      ∀ ⦃x : M⦄, x ∈ A → ∀ ⦃y : M⦄, y ∈ A → x ≠ y → dist (T x) (T y) < dist x y :=
  Iff.rfl

/-- Monotonicity of `IsStrictlyContractiveOn` with respect to subset inclusion. -/
theorem IsStrictlyContractiveOn.mono {A B : Set M} {T : M → M} (hAB : A ⊆ B)
    (hT : IsStrictlyContractiveOn B T) : IsStrictlyContractiveOn A T :=
  fun _ hx _ hy hxy ↦ hT (hAB hx) (hAB hy) hxy

/-- If $T(A) \subseteq A$, then $T$ is strictly contractive on $A$ if and only if $T|_A : A \to A$
is strictly contractive. -/
theorem isStrictlyContractiveOn_iff_subtype {A : Set M} {T : M → M} (hTA : MapsTo T A A) :
    IsStrictlyContractiveOn A T ↔ IsStrictlyContractive (hTA.restrict T A A) := by
  constructor
  · intro hT ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact hT hx hy (fun h ↦ hxy (Subtype.ext h))
  · intro hT x hx y hy hxy
    exact @hT ⟨x, hx⟩ ⟨y, hy⟩ (fun h ↦ hxy (congrArg Subtype.val h))

/-- Every strictly contractive mapping is nonexpansive. -/
theorem IsStrictlyContractive.isNonexpansive {T : M → M} (hT : IsStrictlyContractive T) :
    IsNonexpansive T := by
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (hT hxy).le

/-- Every mapping that is strictly contractive on $A \subseteq M$ is nonexpansive on $A$. -/
theorem IsStrictlyContractiveOn.isNonexpansiveOn {A : Set M} {T : M → M}
    (hT : IsStrictlyContractiveOn A T) : IsNonexpansiveOn A T := by
  intro x hx y hy
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (hT hx hy hxy).le

/-- A mapping $T : M \to M$ is *strictly contractive on orbit* if $Tx \ne x$ implies
$d(T^2 x, Tx) < d(Tx, x)$ for each $x \in M$. -/
def IsStrictlyContractiveOnOrbit (T : M → M) : Prop :=
  ∀ x : M, T x ≠ x → dist (T (T x)) (T x) < dist (T x) x

/-- Definitional equality for `IsStrictlyContractiveOnOrbit`. -/
theorem isStrictlyContractiveOnOrbit_def (T : M → M) :
    IsStrictlyContractiveOnOrbit T =
      (∀ x : M, T x ≠ x → dist (T (T x)) (T x) < dist (T x) x) := by
  rfl

/-- Logical equivalence unfolding `IsStrictlyContractiveOnOrbit`. -/
@[simp]
theorem isStrictlyContractiveOnOrbit_iff {T : M → M} :
    IsStrictlyContractiveOnOrbit T ↔
      ∀ x : M, T x ≠ x → dist (T (T x)) (T x) < dist (T x) x :=
  Iff.rfl

/-- A mapping $T : M \to M$ is *strictly contractive on orbit on $A \subseteq M$* if $Tx \ne x$
implies $d(T^2 x, Tx) < d(Tx, x)$ for each $x \in A$. -/
def IsStrictlyContractiveOnOrbitOn (A : Set M) (T : M → M) : Prop :=
  ∀ ⦃x : M⦄, x ∈ A → T x ≠ x → dist (T (T x)) (T x) < dist (T x) x

/-- Definitional equality for `IsStrictlyContractiveOnOrbitOn`. -/
theorem isStrictlyContractiveOnOrbitOn_def (A : Set M) (T : M → M) :
    IsStrictlyContractiveOnOrbitOn A T =
      (∀ ⦃x : M⦄, x ∈ A → T x ≠ x → dist (T (T x)) (T x) < dist (T x) x) := by
  rfl

/-- Logical equivalence unfolding `IsStrictlyContractiveOnOrbitOn`. -/
@[simp]
theorem isStrictlyContractiveOnOrbitOn_iff {A : Set M} {T : M → M} :
    IsStrictlyContractiveOnOrbitOn A T ↔
      ∀ ⦃x : M⦄, x ∈ A → T x ≠ x → dist (T (T x)) (T x) < dist (T x) x :=
  Iff.rfl

/-- Monotonicity of `IsStrictlyContractiveOnOrbitOn` with respect to subset inclusion. -/
theorem IsStrictlyContractiveOnOrbitOn.mono {A B : Set M} {T : M → M} (hAB : A ⊆ B)
    (hT : IsStrictlyContractiveOnOrbitOn B T) : IsStrictlyContractiveOnOrbitOn A T :=
  fun _ hx hTx ↦ hT (hAB hx) hTx

/-- If $T(A) \subseteq A$, then $T$ is strictly contractive on orbit on $A$ if and only if
$T|_A : A \to A$ is strictly contractive on orbit. -/
theorem isStrictlyContractiveOnOrbitOn_iff_subtype {A : Set M} {T : M → M} (hTA : MapsTo T A A) :
    IsStrictlyContractiveOnOrbitOn A T ↔ IsStrictlyContractiveOnOrbit (hTA.restrict T A A) := by
  constructor
  · intro hT ⟨x, hx⟩ hTx
    exact hT hx (fun h ↦ hTx (Subtype.ext h))
  · intro hT x hx hTx
    exact hT ⟨x, hx⟩ (fun h ↦ hTx (congrArg Subtype.val h))

/-- If $T$ is strictly contractive, then $T$ is strictly contractive on orbit. -/
theorem IsStrictlyContractive.isStrictlyContractiveOnOrbit {T : M → M}
    (hT : IsStrictlyContractive T) : IsStrictlyContractiveOnOrbit T :=
  fun _ hTx ↦ hT hTx

/-- On a $T$-invariant subset $A \subseteq M$, if $T$ is strictly contractive on $A$ and
$T(A) \subseteq A$, then $T$ is strictly contractive on orbit on $A$. -/
theorem IsStrictlyContractiveOn.isStrictlyContractiveOnOrbitOn {A : Set M} {T : M → M}
    (hT : IsStrictlyContractiveOn A T) (hTA : MapsTo T A A) :
    IsStrictlyContractiveOnOrbitOn A T :=
  fun _ hx hTx ↦ hT (hTA hx) hx hTx

/-! ### The weak-regular property (`main.tex`, lines 168–172 and 437) -/

/-- A mapping $T : M \to M$ has the *weak-regular property* if for each $x \in M$ with $x \ne Tx$,
the orbit displacement sequence $n \mapsto d(T^n x, T^{n+1} x)$ is eventually bounded above and
satisfies $\limsup_{n \to \infty} d(T^n x, T^{n+1} x) < d(x, Tx)$. -/
def HasWeakRegularProperty (T : M → M) : Prop :=
  ∀ x : M, x ≠ T x →
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) ∧
      limsup (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) atTop < dist x (T x)

/-- Definitional equality for `HasWeakRegularProperty`. -/
theorem hasWeakRegularProperty_def (T : M → M) :
    HasWeakRegularProperty T =
      (∀ x : M, x ≠ T x →
        IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) ∧
          limsup (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) atTop < dist x (T x)) := by
  rfl

/-- Logical equivalence unfolding `HasWeakRegularProperty`. -/
@[simp]
theorem hasWeakRegularProperty_iff {T : M → M} :
    HasWeakRegularProperty T ↔
      ∀ x : M, x ≠ T x →
        IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) ∧
          limsup (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) atTop < dist x (T x) :=
  Iff.rfl

/-- A mapping $T : M \to M$ has the *weak-regular property on $A \subseteq M$* if for each
$x \in A$ with $x \ne Tx$, the sequence $n \mapsto d(T^n x, T^{n+1} x)$ is bounded above and
satisfies $\limsup_{n \to \infty} d(T^n x, T^{n+1} x) < d(x, Tx)$. -/
def HasWeakRegularPropertyOn (A : Set M) (T : M → M) : Prop :=
  ∀ ⦃x : M⦄, x ∈ A → x ≠ T x →
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) ∧
      limsup (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) atTop < dist x (T x)

/-- Definitional equality for `HasWeakRegularPropertyOn`. -/
theorem hasWeakRegularPropertyOn_def (A : Set M) (T : M → M) :
    HasWeakRegularPropertyOn A T =
      (∀ ⦃x : M⦄, x ∈ A → x ≠ T x →
        IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) ∧
          limsup (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) atTop < dist x (T x)) := by
  rfl

/-- Logical equivalence unfolding `HasWeakRegularPropertyOn`. -/
@[simp]
theorem hasWeakRegularPropertyOn_iff {A : Set M} {T : M → M} :
    HasWeakRegularPropertyOn A T ↔
      ∀ ⦃x : M⦄, x ∈ A → x ≠ T x →
        IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) ∧
          limsup (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) atTop < dist x (T x) :=
  Iff.rfl

/-- Monotonicity of `HasWeakRegularPropertyOn` with respect to subset inclusion. -/
theorem HasWeakRegularPropertyOn.mono {A B : Set M} {T : M → M} (hAB : A ⊆ B)
    (hT : HasWeakRegularPropertyOn B T) : HasWeakRegularPropertyOn A T :=
  fun _ hx hne ↦ hT (hAB hx) hne

omit [PseudoMetricSpace M] in
/-- Iterating the restriction of $T$ to an invariant subset $A$ commutes with the coercion
$A \hookrightarrow M$. -/
theorem coe_iterate_restrict {A : Set M} {T : M → M} (hTA : MapsTo T A A) (x : A) (n : ℕ) :
    (((hTA.restrict T A A)^[n] x : A) : M) = T^[n] (x : M) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (hTA.restrict T A A x)

/-- If $T(A) \subseteq A$, then $T$ has the weak-regular property on $A$ if and only if
$T|_A : A \to A$ has the weak-regular property. -/
theorem hasWeakRegularPropertyOn_iff_subtype {A : Set M} {T : M → M} (hTA : MapsTo T A A) :
    HasWeakRegularPropertyOn A T ↔ HasWeakRegularProperty (hTA.restrict T A A) := by
  have hdist : ∀ x : A,
      (fun n : ℕ ↦ dist ((hTA.restrict T A A)^[n] x) ((hTA.restrict T A A)^[n + 1] x)) =
        (fun n : ℕ ↦ dist (T^[n] (x : M)) (T^[n + 1] (x : M))) := by
    intro x
    ext n
    simp only [Subtype.dist_eq, coe_iterate_restrict]
  constructor
  · intro hT x hne
    rw [hdist x]
    exact hT x.2 (fun h ↦ hne (Subtype.ext h))
  · intro hT x hx hne
    have := hT ⟨x, hx⟩ (fun h ↦ hne (congrArg Subtype.val h))
    rwa [hdist ⟨x, hx⟩] at this

/-- For a nonexpansive mapping $T : M \to M$, `IsBoundedUnder (· ≤ ·) atTop` holds automatically
for the orbit displacement sequence, so `limsup < dist x (T x)` for all $x \ne Tx$ suffices for
`HasWeakRegularProperty T`. -/
theorem IsNonexpansive.hasWeakRegularProperty_of_limsup_lt {T : M → M} (hT : IsNonexpansive T)
    (hlim : ∀ x : M, x ≠ T x →
      limsup (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) atTop < dist x (T x)) :
    HasWeakRegularProperty T := by
  intro x hx
  have hanti := hT.antitone_dist_iterate_succ x
  refine ⟨⟨dist x (T x), eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩, hlim x hx⟩
  simpa using hanti (Nat.zero_le n)

/-- On a $T$-invariant subset $A \subseteq M$, for a mapping that is nonexpansive on $A$,
`IsBoundedUnder (· ≤ ·) atTop` holds automatically along orbits starting in $A$, so
`limsup < dist x (T x)` for all $x \in A$ with $x \ne Tx$ suffices for
`HasWeakRegularPropertyOn A T`. -/
theorem IsNonexpansiveOn.hasWeakRegularPropertyOn_of_limsup_lt {A : Set M} {T : M → M}
    (hTA : MapsTo T A A) (hT : IsNonexpansiveOn A T)
    (hlim : ∀ ⦃x : M⦄, x ∈ A → x ≠ T x →
      limsup (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) atTop < dist x (T x)) :
    HasWeakRegularPropertyOn A T := by
  rw [hasWeakRegularPropertyOn_iff_subtype hTA]
  refine ((isNonexpansiveOn_iff_subtype hTA).mp hT).hasWeakRegularProperty_of_limsup_lt ?_
  intro x hx
  have hlim_x := hlim x.2 (fun h ↦ hx (Subtype.ext h))
  have hdist : (fun n : ℕ ↦ dist ((hTA.restrict T A A)^[n] x) ((hTA.restrict T A A)^[n + 1] x)) =
      fun n : ℕ ↦ dist (T^[n] (x : M)) (T^[n + 1] (x : M)) := by
    ext n
    simp only [Subtype.dist_eq, coe_iterate_restrict]
  rw [hdist, Subtype.dist_eq]
  exact hlim_x

/-- Every nonexpansive mapping that is strictly contractive on orbit has the weak-regular
property. -/
theorem IsNonexpansive.hasWeakRegularProperty_of_isStrictlyContractiveOnOrbit {T : M → M}
    (hT : IsNonexpansive T) (horb : IsStrictlyContractiveOnOrbit T) :
    HasWeakRegularProperty T := by
  intro x hx
  have hanti := hT.antitone_dist_iterate_succ x
  have hle : ∀ᶠ n : ℕ in atTop, dist (T^[n] x) (T^[n + 1] x) ≤ dist (T x) (T (T x)) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    simpa using hanti hn
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) :=
    ⟨dist (T x) (T (T x)), eventually_map.mpr hle⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ dist (T^[n] x) (T^[n + 1] x)) :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun _ ↦ dist_nonneg)
  refine ⟨hbdd, (limsup_le_of_le hcobdd hle).trans_lt ?_⟩
  simpa only [dist_comm] using horb x (Ne.symm hx)

/-- On a $T$-invariant subset $A \subseteq M$, any mapping that is nonexpansive on $A$ and strictly
contractive on orbit on $A$ has the weak-regular property on $A$. -/
theorem IsNonexpansiveOn.hasWeakRegularPropertyOn_of_isStrictlyContractiveOnOrbitOn {A : Set M}
    {T : M → M} (hTA : MapsTo T A A) (hT : IsNonexpansiveOn A T)
    (horb : IsStrictlyContractiveOnOrbitOn A T) : HasWeakRegularPropertyOn A T := by
  rw [hasWeakRegularPropertyOn_iff_subtype hTA]
  have hT_sub := (isNonexpansiveOn_iff_subtype hTA).mp hT
  have horb_sub := (isStrictlyContractiveOnOrbitOn_iff_subtype hTA).mp horb
  exact hT_sub.hasWeakRegularProperty_of_isStrictlyContractiveOnOrbit horb_sub

-- `Papers.arxiv_2104_06748` contains underscores in the paper namespace segment, which triggers
-- Mathlib's `defsWithUnderscore` linter in `runLinter` binaries without paper-namespace exemption.
attribute [nolint defsWithUnderscore]
  IsBestApproximation IsProximinalPair IsBestProximityPair
  IsNoncyclicMap IsCyclicMap Question1Statement Question2Statement
  IsSphericallyCompletePair IsMinimalInvariantBall IsMinimalInvariantBallOn
  IsNonexpansive IsNonexpansiveOn IsStrictlyContractive IsStrictlyContractiveOn
  IsStrictlyContractiveOnOrbit IsStrictlyContractiveOnOrbitOn
  HasWeakRegularProperty HasWeakRegularPropertyOn

end Papers.arxiv_2104_06748
