import Lib.Complex.Variety.Irreducible
import Lib.Field.Transcendence.Dimension

/-!
# Irreducible closed subsets of affine space

This file describes an irreducible affine variety in the Euclidean topology: it is the closure of
each non-empty Zariski open part, and one such part is a finite cover of an open part of affine
space.

Let `P` be a prime ideal of `ℂ[X i, i ∈ κ]` with zero locus `V`, and `h` a polynomial outside `P`.
The part `h ≠ 0` of `V` is dense in `V` (`zeroLocus_subset_closure`). For a homomorphism `φ` from a
polynomial ring to a finitely generated domain `B`, the induced image of the complex points of `B`
is dense in the zero locus of `ker φ` (`zeroLocus_ker_subset_closure`, by Chevalley's theorem). So
if a set is dense in its Zariski closure and this is irreducible, a polynomial image of the set is
dense in its own Zariski closure (`zeroLocus_image_subset_closure`). The part `h ≠ 0` of `V` also
contains a chart (`EtaleChart`, `exists_etaleChart`). This is the complement in `V` of a
hypersurface, which some coordinates map to an open part of `ℂ^d` as a finite unramified cover.
Charts are used in `Lib.Complex.Variety.ProperImmersion`, and period maps lift to their universal
covers.

Reference: Mumford, Algebraic Geometry I: Complex Projective Varieties, 1976, §2C.
-/

open Topology

/-! ### Coordinates of complex points -/

namespace AlgHom

variable {κ B : Type*} [CommRing B] [Algebra ℂ B] (φ : MvPolynomial κ ℂ →ₐ[ℂ] B)

/-- The coordinates in `ℂ^κ` of a complex point `x` of `B`, for a homomorphism `φ` from `ℂ[X]` to
`B`: the values of `x` on the images of the variables. -/
noncomputable abbrev coords (x : ComplexPoint ℂ B) : κ → ℂ := x ∘ φ ∘ .X

theorem eval_coords (x : ComplexPoint ℂ B) (f : MvPolynomial κ ℂ) :
    f.eval (φ.coords x) = x (φ f) :=
  (MvPolynomial.comp_aeval_apply _ (x.comp φ) f).symm.trans (by simp)

end AlgHom

/-! ### The zero locus of a prime ideal -/

namespace MvPolynomial

open Ideal.Quotient (mkₐ)

variable {κ ι : Type*} {P : Ideal (MvPolynomial κ ℂ)} {h : MvPolynomial κ ℂ}

/-- The classes of the variables generate `ℂ[X] / P`. -/
theorem adjoin_range_mk_X : Algebra.adjoin ℂ (Set.range fun i ↦ Ideal.Quotient.mk P (X i)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, ← mkₐ_eq_aeval, AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective ℂ P

/-- The coordinate tuples of the complex points of `ℂ[X] / P` form the zero locus of `P`. -/
theorem range_coords_mkₐ : Set.range (mkₐ ℂ P).coords = zeroLocus ℂ P := by
  refine subset_antisymm (Set.range_subset_iff.2 fun x f hf ↦ ?_) fun u hu ↦
    ⟨Ideal.Quotient.liftₐ P (aeval u) hu, _root_.funext (aeval_X u)⟩
  simp [AlgHom.eval_coords, Ideal.Quotient.eq_zero_iff_mem.2 hf]

theorem image_coords_mkₐ_ne_zero :
    (mkₐ ℂ P).coords '' {x | x (mkₐ ℂ P h) ≠ 0} = {u ∈ zeroLocus ℂ P | eval u h ≠ 0} := by
  simp only [← AlgHom.eval_coords, ← range_coords_mkₐ]
  exact Set.image_preimage_eq_range_inter (t := {u | eval u h ≠ 0})

variable [Fintype κ]

theorem isEmbedding_coords_mkₐ : IsEmbedding (mkₐ ℂ P).coords :=
  (ComplexPoint.isClosedEmbedding_generators adjoin_range_mk_X).isEmbedding

variable [P.IsPrime]

/-- If `h` lies outside the prime ideal `P`, the part `h ≠ 0` of the zero locus of `P` is dense in
it in the Euclidean topology. -/
theorem zeroLocus_subset_closure (hh : h ∉ P) :
    zeroLocus ℂ P ⊆ closure {u ∈ zeroLocus ℂ P | eval u h ≠ 0} := by
  rw [← image_coords_mkₐ_ne_zero, ← range_coords_mkₐ]
  exact isEmbedding_coords_mkₐ.continuous.range_subset_closure_image_dense
    (ComplexPoint.dense_ne_zero (Ideal.Quotient.eq_zero_iff_mem.not.2 hh))

variable (P) in
/-- Given countably many polynomials, the zero locus of a prime ideal `P` has a point at which only
those of them that lie in `P` vanish. -/
theorem exists_mem_zeroLocus_forall_mem {𝓕 : Set (MvPolynomial κ ℂ)} (countable : 𝓕.Countable) :
    ∃ x ∈ zeroLocus ℂ P, ∀ F ∈ 𝓕, eval x F = 0 → F ∈ P := by
  -- By Baire's theorem only the class zero among their classes vanishes at some point `x`.
  obtain ⟨x, general⟩ :=
    (ComplexPoint.dense_forall_eq_zero (k := ℂ) (countable.image (mkₐ ℂ P))).nonempty
  exact ⟨_, range_coords_mkₐ.le ⟨x, rfl⟩,
    by simpa [AlgHom.eval_coords, Ideal.Quotient.eq_zero_iff_mem] using general⟩

/-! ### Polynomial images -/

variable [Fintype ι]

open PrimeSpectrum in
/-- **The image of a variety is dense in its Zariski closure** (Chevalley). Let `φ` map a polynomial
ring to a finitely generated domain `B`. The coordinate tuples of the complex points of `B` are
dense in the zero locus of the kernel, for the Euclidean topology. -/
theorem zeroLocus_ker_subset_closure {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (φ : MvPolynomial ι ℂ →ₐ[ℂ] B) :
    zeroLocus ℂ (RingHom.ker φ) ⊆ closure (.range φ.coords) := by
  -- By Chevalley's theorem the image of `Spec B` is a finite union of pieces `V(T.g) ∖ V(T.f)`.
  have finite : φ.toRingHom.FinitePresentation := by
    algebraize [φ.toRingHom]
    exact Algebra.FinitePresentation.of_finiteType.1 (.of_restrictScalars_finiteType ℂ _ _)
  obtain ⟨pieces, range_eq : ⋃ T ∈ pieces, T.toSet = .range (PrimeSpectrum.comap φ.toRingHom)⟩ :=
    exists_constructibleSetData_iff.2 (isConstructible_range_comap finite)
  -- One piece contains the image of the generic point. Its points `v` are dense.
  obtain ⟨T, mem, equations : Set.range T.g ⊆ RingHom.ker φ, ne⟩ :=
    Set.mem_iUnion₂.1 (range_eq.ge ⟨⊥, rfl⟩)
  have := RingHom.ker_isPrime φ
  replace ne : T.f ∉ RingHom.ker φ := by simpa using ne
  refine (zeroLocus_subset_closure ne).trans (closure_mono fun v ⟨hv, off⟩ ↦ ?_)
  -- So a prime `𝔮` of `B` lies above `v`. By the Nullstellensatz it has a zero `u`, which maps to
  -- `v`.
  have in_piece : ⟨_, RingHom.ker_isPrime (eval v)⟩ ∈ T.toSet := ⟨equations.trans hv, by simpa⟩
  obtain ⟨𝔮, above⟩ := range_eq.le (Set.mem_biUnion mem in_piece)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_algHom_le_ker ℂ ℂ 𝔮.2.ne_top
  have equation (i) : φ (X i - .C (v i)) ∈ 𝔮.asIdeal := (congrArg asIdeal above).ge (by simp)
  exact ⟨u, _root_.funext fun i ↦ by simpa [sub_eq_zero] using hu (equation i)⟩

/-- **Density passes to images.** Let the set `C` be dense in its Zariski closure for the Euclidean
topology, and let this closure be irreducible. Then the image of `C` under a polynomial map `F` is
dense in its Zariski closure too. -/
theorem zeroLocus_image_subset_closure {C : Set (κ → ℂ)} (prime : (vanishingIdeal ℂ C).IsPrime)
    (dense : zeroLocus ℂ (vanishingIdeal ℂ C) ⊆ closure C) (F : ι → MvPolynomial κ ℂ) :
    zeroLocus ℂ (vanishingIdeal ℂ ((eval · ∘ F) '' C)) ⊆ closure ((eval · ∘ F) '' C) := by
  -- The ideal of the image is the kernel of the substitution `φ` of `F` into the coordinate ring.
  let π := mkₐ ℂ (vanishingIdeal ℂ C)
  let φ := π.comp (bind₁ F)
  have ideal_eq : vanishingIdeal ℂ ((eval · ∘ F) '' C) = RingHom.ker φ := by
    ext q
    simp [π, φ, Ideal.Quotient.eq_zero_iff_mem, aeval_bind₁, ← aeval_eq_eval, Function.comp_def]
  rw [ideal_eq]
  refine (zeroLocus_ker_subset_closure φ).trans (closure_minimal ?_ isClosed_closure)
  -- The point `u` of the Zariski closure of `C` is a limit of points of `C`. Apply `F`.
  rintro _ ⟨u, rfl⟩
  have value : φ.coords u = eval (π.coords u) ∘ F := by
    ext
    simp [φ, π.eval_coords]
  exact value ▸ mem_closure_image (continuous_pi fun i ↦ (F i).continuous_eval).continuousAt
    (dense (range_coords_mkₐ.le ⟨u, rfl⟩))

/-! ### An irreducible variety as a finite cover -/

/-- A chart of the zero locus of `P` over some of its coordinates `y = (u (j 1), …, u (j d))`: the
part `Δ(y) ≠ 0`, which `y` presents as a finite unramified cover of the set `Δ ≠ 0` in `ℂ^d`. The
parabola `w² = z` without its vertex is an example, with `y = Δ = z`. -/
structure EtaleChart.{u} {κ : Type u} [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) where
  /-- The number of coordinates, which is the dimension of the chart. -/
  d : ℕ
  /-- The indices of the coordinates to which the chart projects. -/
  j : Fin d → κ
  /-- The coordinate ring of the chart. -/
  B : Type u
  [commRing : CommRing B]
  [isDomain : IsDomain B]
  [algebra : Algebra ℂ B]
  /-- The restriction of polynomials to the chart. -/
  φ : MvPolynomial κ ℂ →ₐ[ℂ] B
  ker_eq : RingHom.ker φ = P
  /-- The equation of the hypersurface that is removed from `ℂ^d`. -/
  Δ : MvPolynomial (Fin d) ℂ
  finiteEtale : Algebra.FiniteEtaleAway (φ ∘ X ∘ j) Δ
  /-- The complex points of the ring have the topology of a subset of `ℂ^κ`. -/
  isEmbedding : IsEmbedding φ.coords
  /-- They form the part `Δ(y) ≠ 0` of the zero locus of `P`. -/
  range_eq : Set.range φ.coords = {u ∈ zeroLocus ℂ P | eval u (rename j Δ) ≠ 0}

attribute [instance] EtaleChart.commRing EtaleChart.isDomain EtaleChart.algebra

open ComplexPoint in
/-- If `h` lies outside the prime ideal `P`, then the zero locus of `P` has a chart on which `h` is
a unit. -/
theorem exists_etaleChart (hh : h ∉ P) : ∃ c : EtaleChart P, IsUnit (c.φ h) := by
  -- Some coordinates `y` form a transcendence basis of `A = ℂ[X] / P`.
  let A := MvPolynomial κ ℂ ⧸ P
  let x (i) : A := mkₐ ℂ P (X i)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) A :=
    ⟨fun _ ↦ .of_mem (adjoin_range_mk_X.ge trivial)⟩
  have : FaithfulSMul ℂ A := (faithfulSMul_iff_algebraMap_injective ..).2 (RingHom.injective _)
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict ℂ x
  let j (i) : κ := (Finite.equivFin T).symm i
  let z := x ∘ j
  replace basis : IsTranscendenceBasis ℂ z := basis.comp_equiv (Finite.equivFin T).symm
  -- For some multiple `Δ(y) ≠ 0` of `h` the algebra `B = A[1/Δ(y)]` is finite and étale over
  -- `ℂ[y, 1/Δ]`.
  obtain ⟨Δ, ne : aeval z Δ ≠ 0, dvd : mkₐ ℂ P h ∣ aeval z Δ, finiteEtale⟩ :=
    basis.exists_finiteEtaleAway (Ideal.Quotient.eq_zero_iff_mem.not.2 hh)
  have mk_eq : mkₐ ℂ P (rename j Δ) = aeval z Δ := by
    rw [rename_eq_aeval]
    exact comp_aeval_apply ..
  let B := Localization.Away (aeval z Δ)
  have : IsDomain B := Localization.Away.isDomain ne
  -- The points of `B` are those of `A` at which `Δ(y) ≠ 0`, with the same topology.
  let ι := IsScalarTower.toAlgHom ℂ A B
  have injective : Function.Injective ι :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors ne)
  let c : EtaleChart P :=
    { d := Nat.card T, j, B, Δ
      φ := ι.comp (mkₐ ℂ P)
      ker_eq := (RingHom.ker_comp_of_injective _ injective).trans Ideal.mk_ker
      finiteEtale := finiteEtale B
      isEmbedding := isEmbedding_coords_mkₐ.comp (isEmbedding_domRestrict (.powers (aeval z Δ)))
      range_eq := (Set.range_comp (mkₐ ℂ P).coords (AlgHom.domRestrict A)).trans <| by
        rw [range_domRestrict_away (aeval z Δ), ← mk_eq, image_coords_mkₐ_ne_zero] }
  exact ⟨c, IsLocalization.Away.isUnit_of_dvd (aeval z Δ) dvd⟩

namespace EtaleChart

variable (c : EtaleChart P)

/-- The chart as a Riemann domain over `ℂ^d`. -/
noncomputable abbrev domain := c.finiteEtale.etale.domain

omit [P.IsPrime]

theorem coords_mem_zeroLocus (x : ComplexPoint ℂ c.B) : c.φ.coords x ∈ zeroLocus ℂ P :=
  (c.range_eq.le ⟨x, rfl⟩).1

/-- The coordinates of a chart are algebraically independent modulo `P`. -/
theorem eq_zero {Q : MvPolynomial (Fin c.d) ℂ} (relation : rename c.j Q ∈ P) : Q = 0 := by
  have zero : c.φ (rename c.j Q) = 0 := c.ker_eq.ge relation
  rw [rename_eq_aeval, comp_aeval_apply] at zero
  exact c.finiteEtale.etale.isTranscendenceBasis.1.eq_zero_of_aeval_eq_zero Q zero

/-- The dimension of a chart is at most the transcendence degree of a point `w` whose equations lie
in `P`, as the coordinates of the chart are independent at `w`. -/
theorem d_le_pointDim {K : Type*} [Field K] [Algebra ℂ K] {w : κ → K}
    (le : RingHom.ker (aeval w) ≤ P) : c.d ≤ pointDim ℂ w := by
  have free : AlgebraicIndependent ℂ (w ∘ c.j) := algebraicIndependent_iff.2 fun R zero ↦
    c.eq_zero (le ((aeval_rename ..).trans zero))
  simpa using free.card_le_pointDim

theorem rename_notMem : rename c.j c.Δ ∉ P := fun mem ↦
  c.finiteEtale.isUnit.ne_zero (by simp [c.eq_zero mem])

/-- Near a point `x` of the chart the variety is a graph over its projection: that of the sheet
through `x`. -/
theorem eventually_coords_sheet_eq (x : ComplexPoint ℂ c.B) :
    ∀ᶠ u in 𝓝[zeroLocus ℂ P] c.φ.coords x, c.φ.coords (c.domain.sheet x (u ∘ c.j)) = u := by
  have off : ∀ᶠ u in 𝓝 (c.φ.coords x), eval u (rename c.j c.Δ) ≠ 0 :=
    (continuous_eval _).continuousAt.eventually_ne (c.range_eq.le ⟨x, rfl⟩).2
  have near : Filter.map c.φ.coords (𝓝 x) = 𝓝[zeroLocus ℂ P] c.φ.coords x := by
    rw [c.isEmbedding.map_nhds_eq, c.range_eq]
    exact (nhdsWithin_restrict' _ off).symm
  rw [← near]
  exact (c.domain.eventually_sheet_apply x).mono fun _ ↦ congrArg c.φ.coords

end EtaleChart

end MvPolynomial
