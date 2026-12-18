import Lib.Elimination.Root.PrimitiveElement
import Lib.Ramification.Branch
import New.Shimura.GaloisOrbit.Families.AlgebraicCover
import New.Shimura.GaloisOrbit.UniformizedModel.Covers
import New.Shimura.GaloisOrbit.Families.SparseTranslates

/-!
# The function field of a cover over a family of pairs

To bound the primes at which a point meets a Galois conjugate or the boundary
(`Families.DegeneratePlaces`), one builds a small function that vanishes to high order on certain
branches of a function field; its value at the pair is highly divisible at these primes. This file
bounds the degree of that field and counts branches. Let `Λ` be a finite cover, such as a level
structure, of a quotient `Γ\Pt` (`UniformizedModel`), and `R` a family of pairs, with deck group
`G`, over a variety `𝓜` that is finite over `t`-space off a discriminant. A generic member of `R`
has transcendental complex coordinates; with the values of `Λ` they generate the field `E / ℚ(t)`
(`functionField`).
A *branch* is here a Puiseux expansion, an embedding of `E` in `ℂ((X))` with
`t i ↦ t i * (X ^ e) ^ b i` (`IsPuiseuxBranch`), for a ramification index `e` and exponents `b`;
`Families.FewBranches` shows that, after an automorphism of the coefficients, it is the expansion
along a lifted punctured disc, like the branch of a `Degeneration`. The letter `X` is also the size
of `𝓜`.
Bounds are values of a `GrowthScale`: read `σ (s + c)` as polynomial in `σ s`.

The degree `[E : ℚ(t)]` is polynomial in the sizes of `Λ` and `𝓜` (`finrank_functionField_le`). Main
result, `ncard_mul_le_finrank_of_isSparse`: `G` permutes the at most `[E : ℚ(t)]` branches, so a set
`B` of them has at most `[E : ℚ(t)] / K` members if the `γ` that return a member to `B` have density
at most `1 / K`. `Families.FewBranches` applies this to the branches that imitate a ramified prime
(`gluingBranches`), where those `γ` act as Galois conjugations.
-/

open MvPolynomial Size Set Filter Topology IntermediateField AffineBranch Ramification LaurentSeries

namespace UniformizedModel

variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt} {x : Bool → Pt} {d X Z e : ℕ}
  {C : M.PairChart x} {Λ Λ' : M.Cover} {τ : ℂ ≃+* ℂ} {μ : ℂˣ}
  {ρ : (Bool × Option M.κ) ⊕ Bool × Λ.Index → ℂ⸨X⸩}

/-! ### Series that imitate a degenerate prime

The dictionary is this: `X ^ e` plays a uniformiser of the field of the pair, the constant term of a
series the reduction modulo the prime, and the rotations `X ↦ ζ X` with `ζ ^ e = 1` the inertia
group. In this file `ρ` is a tuple of series. The map `twist τ μ` applies `τ` to the coefficients of
a series and puts `μ X` for `X`; it is unrelated to `Λ.twist g`, the self-map of the indices of the
cover by which `g ∈ Γ` acts. -/

variable (Λ e ρ) in
/-- Let `ρ` list the Laurent expansions of the coordinates of a pair on the cover `Λ`, along a
branch of ramification index `e`; the index `.inr (j, a)` is the function `a` of `Λ` at the point
`j`, and `.inl` indexes the affine coordinates. The element `g ∈ Γ` *glues* along the branch if it
matches the level structures in the limit. The last argument is `C.diagonal` in use. Case `true`
(the two points meet): the coordinates of `Λ` at the first point and at `g` times the second have
the same constant terms. Case `false` (boundary): those at the first point arise from those at
`g` times the first point by a rotation `X ↦ ζ X` with `ζ ^ e = 1`. At a cusp of a modular curve,
with `X` a root of `q`, the unipotent stabiliser of the cusp acts in this way. -/
def Cover.Glues (g : M.Γ) : Bool → Prop
  | true => ∀ a, (ρ (.inr (false, a))).coeff 0 = (ρ (.inr (true, (Λ.twist g).1 a))).coeff 0
  | false => ∃ ζ : ℂˣ, ζ ^ e = 1 ∧
      ∀ a, rescale ζ (ρ (.inr (false, (Λ.twist g).1 a))) = ρ (.inr (false, a))

/-- Gluing is unchanged if an automorphism `τ` of `ℂ` is applied to the coefficients of all
expansions and `μ X` is substituted for `X`. -/
theorem Cover.glues_twist_iff {g} :
    ∀ {b}, Λ.Glues e (LaurentSeries.twist τ.toRingHom μ ∘ ρ) g b ↔ Λ.Glues e ρ g b
  | true => by simp [Glues]
  | false => (Units.mapEquiv τ.toMulEquiv).surjective.exists.trans <| by
    simp [Glues, rotate_twist_eq_iff, ← map_pow, -AlgHom.coe_mk]

namespace PairChart

variable (C Λ e ρ) in
/-- The Puiseux expansions `ρ` of the coordinates of a pair imitate a prime at which the pair `x`
degenerates and the cover `Λ` has good reduction. No coordinate has a pole, and the two
points have the same limit. Moreover, if `g ∈ Γ` matches their level
structures on `Λ` in the limit (`Glues`), then a Galois conjugation matches those of the algebraic
points `x` in the same way. The expansions along a branch that sums to the pair at a
degenerate prime have this property (`gluesConjugates_of_mem_summable`). Off the boundary, inertia
takes the first point to the second, and equal constant terms make the values on `Λ` congruent; as
`Λ` is unramified there, inertia matches them exactly. On the boundary a rotation acts on the values
as an inertia element. -/
structure GluesConjugates : Prop where
  /-- No coordinate has a pole along the branch. -/
  regular : ∀ i, 0 ≤ (ρ i).orderTop
  /-- The constant terms of the affine coordinates form a degenerate pair: its points coincide, off
  the boundary in a diagonal chart and on it otherwise. -/
  degenerates : C.IsDegenerate fun j c ↦ (ρ (.inl (j, some c))).coeff 0
  /-- If `g` glues, then `g` times the second (diagonal chart) or first (boundary chart) given point
  is Galois conjugate to the first on `Λ`. -/
  exists_isConjugate : ∀ g, Λ.Glues e ρ g C.diagonal →
    ∃ τ, Λ.IsConjugate τ (x false) (g • x C.diagonal)

/-- The property `GluesConjugates` is preserved if an automorphism `τ` of `ℂ` is applied to the
coefficients of all expansions and `μ X` is substituted for `X`. -/
theorem GluesConjugates.twist (h : C.GluesConjugates e Λ ρ) (τ : ℂ ≃+* ℂ) (μ : ℂˣ) :
    C.GluesConjugates e Λ (twist τ.toRingHom μ ∘ ρ) where
  regular i := le_orderTop_of_coeff_eq_zero (h.regular i)
  degenerates :=
    { eq := by simpa [funext_iff] using h.degenerates.eq
      diagonal_iff := by simpa [IsOffZeroLocus] using h.degenerates.diagonal_iff }
  exists_isConjugate g glues := h.exists_isConjugate g (Cover.glues_twist_iff.1 glues)

/-- The property `GluesConjugates` passes to a divisor `n` of the ramification index: a rotation of
order dividing `n` has order dividing `e`. -/
theorem GluesConjugates.of_dvd (h : C.GluesConjugates e Λ ρ) {n} (dvd : n ∣ e) :
    C.GluesConjugates n Λ ρ where
  __ := h
  exists_isConjugate g glues := h.exists_isConjugate g <| by
    generalize C.diagonal = b at glues
    cases b
    · exact glues.imp fun _ ↦ .imp_left (rootsOfUnity_le_of_dvd dvd ·)
    · exact glues

namespace FamilyThroughPair

variable {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} {R : C.FamilyThroughPair 𝓜}
  (𝔮 : R.GenericMember) (Λ) {σ : GrowthScale} {s : ℕ}

/-! ### The function field at a generic member `𝔮` -/

namespace GenericMember

/-- The function field of the cover `Λ` pulled back to the family: the subfield of `ℂ` generated
over `ℚ(t)` by the affine coordinates `ξ` of the two points of `𝔮` and the values of the coordinate
functions of `Λ` at them. -/
noncomputable def functionField : IntermediateField 𝓜.baseField ℂ :=
  adjoin 𝓜.baseField (range (R.coverCoordinates Λ 𝔮))

/-- The generators of the function field of `Λ`: the coordinates of the generic member on the model
and on the cover. Composing with a branch gives their Laurent series. -/
noncomputable def generator (i : (Bool × Option M.κ) ⊕ Bool × Λ.Index) : 𝔮.functionField Λ :=
  ⟨R.coverCoordinates Λ 𝔮 i, subset_adjoin _ _ ⟨i, rfl⟩⟩

variable (Λ') in
/-- The function field of a fibre product contains that of the first factor. -/
theorem functionField_le_fiberProduct : 𝔮.functionField Λ ≤ 𝔮.functionField (Λ.fiberProduct Λ') :=
  adjoin.mono _ _ _ <| range_subset_iff.2 fun i ↦ ⟨reindex (fun _ ↦ .inl) i, by cases i <;> rfl⟩

/-- The function field contains the generators of the ring of the cover off the discriminant. -/
theorem union_subset_functionField :
    coordinatesOff 𝓜.t 𝓜.disc ∪ range (R.coverCoordinates Λ 𝔮) ⊆ 𝔮.functionField Λ :=
  union_subset (coordinatesOff_subset (range_subset_iff.2 (generator_mem_intermediateField _)))
    (subset_adjoin ..)

/-- The function field of `Λ` is a finite extension of `ℚ(t)`. -/
instance : FiniteDimensional 𝓜.baseField (𝔮.functionField Λ) :=
  𝓜.finiteDimensional_adjoin_range (𝔮.coverCoordinates_mem_integralOver Λ)

variable {Λ}

/-- A homomorphism over `ℚ(t)` from the function field is determined by its values on the
generators. -/
theorem algHom_ext {F : Type} [Field F] [Algebra 𝓜.baseField F]
    {φ ψ : 𝔮.functionField Λ →ₐ[𝓜.baseField] F}
    (eq : ∀ i, φ (𝔮.generator Λ i) = ψ (𝔮.generator Λ i)) : φ = ψ :=
  algHom_ext_of_eq_adjoin _ rfl fun _ ⟨i, hi⟩ ↦ hi ▸ eq i

/-- The degree of the function field over `ℚ(t)` is at most the degree bound `X` of the variety `𝓜`
times the numbers of sheets of the cover `Λ` at the two points, which `Cover.size` bounds. -/
theorem finrank_functionField_le :
    Module.finrank 𝓜.baseField (𝔮.functionField Λ) ≤ X * Λ.size ^ 2 := by
  -- Over the field `E` of `ξ` a conjugate of the coordinates is given by a point of the cover above
  -- each of the two points, that is, by two members of `Λ.twists`.
  let E := adjoin 𝓜.baseField (range 𝓜.ξ)
  have le : E ≤ adjoin 𝓜.baseField (range (R.coverCoordinates Λ 𝔮)) :=
    adjoin.mono _ _ _ (𝔮.range_ξ_subset Λ)
  let permute (u : Bool → Λ.twists) := R.coverCoordinates Λ 𝔮 ∘ reindex fun j ↦ (u j).1
  have conjugates : MulAction.orbit Gal(ℂ/E) (R.coverCoordinates Λ 𝔮) ⊆ range permute := by
    rintro _ ⟨τ, rfl⟩
    -- An automorphism over `E` fixes `ξ`, so it permutes the values.
    exact (R.exists_comp_coverCoordinates_eq Λ (τ := τ) fun i ↦
      τ.commutes ⟨_, subset_adjoin _ _ ⟨i, congrFun 𝔮.coord_eq.symm i⟩⟩).imp fun _ ↦ .symm
  calc Module.finrank 𝓜.baseField (𝔮.functionField Λ)
    _ = Module.finrank 𝓜.baseField E * Module.finrank E (extendScalars le) := by
        rw [← relfinrank_eq_finrank_of_le, finrank_bot_mul_relfinrank le, functionField]
    _ ≤ X * Nat.card (Bool → Λ.twists) := by
        grw [𝓜.finrank_le, extendScalars_adjoin le, finrank_adjoin_eq_ncard_orbit E Gal(ℂ/E),
          ncard_le_ncard conjugates]
        exact Nat.mul_le_mul_left _ (Finite.card_range_le permute)
    _ ≤ X * Λ.size ^ 2 := by
        grw [Nat.card_fun, Nat.card_coe_set_eq, Λ.ncard_twists_le, Nat.card_eq_fintype_card,
          Fintype.card_bool]

/-- **A small primitive element.** Let `σ s` bound the degree and growth of the cover `Λ` and the
equations of the variety `𝓜`, and put `g = σ (s + 9)`. The function field is generated over `ℚ(t)`
by one function that is integral over `ℤ[t]` and at most `2 ^ g max (1, |t|) ^ g`. -/
theorem exists_primitive_element (size : Λ.size ≤ σ s) (hX : X ≤ σ s) : ∃ u : 𝔮.functionField Λ,
    𝓜.baseField⟮u⟯ = ⊤ ∧ IsIntegralOfGrowth (σ (s + 9)) (σ (s + 9)) 𝓜.t (u : ℂ) := by
  -- The functions of growth `g` span the generators over `ℚ(t)`, and so do few of them, the `x i`.
  set g := σ (s + 5) with g_eq
  let S := {a : 𝔮.functionField Λ | IsIntegralOfGrowth g g 𝓜.t a.1}
  obtain ⟨x, growth : ∀ i, x i ∈ S, span_eq, -⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq 𝓜.baseField S
  have degree : Module.finrank 𝓜.baseField (𝔮.functionField Λ) ≤ 2 ^ g :=
    GrowthScale.le_two_pow_of_le (𝔮.finrank_functionField_le.trans (by small))
  let h : 𝓜.baseField :=
    ⟨aeval 𝓜.t 𝓜.disc, eval₂_mem (by simp) (range_subset_iff.1 (subset_adjoin ℚ _))⟩
  have h_ne : h ^ Λ.size ≠ 0 := by simp [h, Subtype.ext_iff, 𝓜.isDiscriminant.ne]
  have spans (i) : 𝔮.generator Λ i ∈ Submodule.span 𝓜.baseField (range x) := by
    -- A power of the discriminant `h` clears the poles of a generator.
    have integral : IsIntegralOfGrowth Λ.size Λ.size 𝓜.ξ (𝔮.generator Λ i : ℂ) :=
      𝔮.coord_eq ▸ R.isIntegralOfGrowth_coverCoordinates Λ _ i
    rw [span_eq, ← Submodule.smul_mem_iff _ h_ne]
    exact Submodule.subset_span ((𝓜.isDiscriminant.pow_mul integral).mono (by small) (by small))
  -- The generators lie in the field of the `x i`, which is therefore everything.
  have top : adjoin 𝓜.baseField (range x) = ⊤ := by
    refine top_unique ((adjoin_range_coord_eq_top ..).ge.trans (adjoin_le_iff.2 ?_))
    rintro _ ⟨i, rfl⟩
    exact algebra_adjoin_le_adjoin _ _ (Algebra.span_le_adjoin _ _ (spans i))
  -- A primitive element is a short sum of these with small coefficients `c`.
  obtain ⟨c, c_le, primitive⟩ := exists_primitive_element_coeff_le_finrank top
  rw [finrank_top'] at c_le
  have term (i) : IsIntegralOfGrowth (g + g) g 𝓜.t (c i * x i : ℂ) := by
    simpa using (IntegrallyDominates.natCast ((c_le i).trans degree)).mul (growth i)
  -- Coefficients and the number of terms are at most the degree, and cost a factor `2 ^ g` each.
  have sum : IsIntegralOfGrowth (g + g + g) g 𝓜.t (∑ i, c i * x i : ℂ) :=
    .sum (by grw [Finset.card_fin, Submodule.finrank_le, degree]) fun i _ ↦ term i
  exact ⟨_, primitive, by simpa using sum.mono (by small [g_eq.le]) (by small [g_eq.le])⟩

/-! ### Counting branches -/

variable (Λ) in
/-- For each deck transformation `γ` of the family there is an endomorphism of the function field
over `ℚ(t)` that takes the coordinates of the generic member `𝔮` to those of `γ 𝔮`. -/
theorem exists_algHom_apply_generator (γ : R.G) :
    ∃ η : 𝔮.functionField Λ →ₐ[𝓜.baseField] 𝔮.functionField Λ,
      ∀ i, (η (𝔮.generator Λ i) : ℂ) = R.coverCoordinates Λ (γ • 𝔮.1) i := by
  -- The coordinates of `γ 𝔮` are those of a point of the cover over `t`, so they are conjugates of
  -- those of `𝔮`.
  obtain ⟨c, -, -, c_eq⟩ := 𝔮.exists_branch_comp_coord_eq Λ
  have above : c (γ • 𝔮.1) ∘ regularOff.base = 𝓜.t :=
    calc _ = R.p (γ • 𝔮.1) := c.apply_eq _
      _ = 𝓜.t := (R.p.apply_smul γ _).trans 𝔮.p_eq
  obtain ⟨η, conjugate⟩ :=
    regularOff.exists_conjugate_eq_comp_coord (𝔮.finiteEtaleAway Λ AlgebraicNumber).etale above
  have eq : η.toAlgHom ∘ R.coverCoordinates Λ 𝔮 = R.coverCoordinates Λ (γ • 𝔮.1) :=
    conjugate.trans (c_eq _)
  -- This `η` permutes the generators, so it maps the field into itself.
  have maps : (𝔮.functionField Λ).map η.toAlgHom ≤ 𝔮.functionField Λ := by
    rw [functionField, adjoin_map, ← range_comp, eq, R.coverCoordinates_smul]
    exact adjoin.mono _ _ _ (range_comp_subset_range ..)
  exact ⟨(IntermediateField.inclusion maps).comp (equivMap _ _).toAlgHom, congrFun eq⟩

variable (Λ) in
/-- The endomorphism over `ℚ(t)` of the function field that a deck transformation `γ` induces: it
takes the coordinates of the generic member `𝔮` to those of `γ 𝔮`. -/
noncomputable def deckHom (γ : R.G) : 𝔮.functionField Λ →ₐ[𝓜.baseField] 𝔮.functionField Λ :=
  (𝔮.exists_algHom_apply_generator Λ γ).choose

theorem coe_deckHom_generator (γ : R.G) (i) :
    (𝔮.deckHom Λ γ (𝔮.generator Λ i) : ℂ) = R.coverCoordinates Λ (γ • 𝔮.1) i :=
  (𝔮.exists_algHom_apply_generator Λ γ).choose_spec i

/-- A deck transformation permutes the generators by the twists of its two monodromy elements. -/
theorem deckHom_generator (γ : R.G) (i) : 𝔮.deckHom Λ γ (𝔮.generator Λ i) =
    𝔮.generator Λ (reindex (fun j ↦ Λ.twist ((R.point j).monodromy γ)) i) :=
  Subtype.ext ((𝔮.coe_deckHom_generator γ i).trans (congrFun (R.coverCoordinates_smul Λ γ _) i))

/-- **Counting branches by monodromy.** Let `B` be a set of branches of the function field `E`,
embeddings in `ℂ((X))` of one index `e` above one monomial curve. A deck transformation `γ`
acts on them: `γ φ` is the composite of `φ` with the endomorphism that `γ` induces (`deckHom`).
If for each `φ ∈ B` the set `{γ | γ φ ∈ B}` has density at most `1 / K` (`IsSparse`), then
`|B| K ≤ [E : ℚ(t)]`. -/
theorem ncard_mul_le_finrank_of_isSparse {B : Set (𝔮.functionField Λ →+* ℂ⸨X⸩)} {b y}
    (expansion : ∀ φ ∈ B, IsPuiseuxBranch e b y φ)
    {K : ℕ} (rare : ∀ φ ∈ B, IsSparse K fun γ ↦ φ.comp (𝔮.deckHom Λ γ) ∈ B) :
    B.ncard * K ≤ Module.finrank 𝓜.baseField (𝔮.functionField Λ) := by
  -- The maps `η γ` of the field take the coordinates of `𝔮` to those of `γ 𝔮`. So they compose as
  -- the `γ` do, and act on the set `Ω` of all branches.
  let η := 𝔮.deckHom Λ
  have one : η 1 = .id .. :=
    𝔮.algHom_ext fun i ↦ Subtype.ext (by rw [coe_deckHom_generator, one_smul]; rfl)
  have mul (γ δ) : η (γ * δ) = (η δ).comp (η γ) := 𝔮.algHom_ext fun i ↦ Subtype.ext <| by
    rw [AlgHom.comp_apply, 𝔮.deckHom_generator γ, coe_deckHom_generator, coe_deckHom_generator,
      mul_smul, R.coverCoordinates_smul, Function.comp_apply]
  let Ω := {φ : 𝔮.functionField Λ →+* ℂ⸨X⸩ // IsPuiseuxBranch e b y φ}
  obtain ⟨_, card_le⟩ : Finite Ω ∧ Nat.card Ω ≤ _ := finite_and_card_isPuiseuxBranch_le_finrank
  let _ : MulAction R.G Ω :=
    { smul γ φ := ⟨φ.1.comp (η γ), φ.2.comp (η γ)⟩
      one_smul φ := Subtype.ext congr(φ.1.comp ($one).toRingHom)
      mul_smul γ δ φ := Subtype.ext congr(φ.1.comp ($(mul γ δ)).toRingHom) }
  calc B.ncard * K = ((↑) ⁻¹' B : Set Ω).ncard * K := by
        rw [ncard_preimage_of_injective_subset_range Subtype.val_injective
          (by simpa using! expansion)]
    _ ≤ _ := (IsSparse.ncard_mul_le fun φ : Ω ↦ rare φ).trans card_le

end GenericMember

variable {𝔮 Λ}

/-- Let the cover `Λ'` lie above the cover `Λ`. Take the Puiseux expansions of the function field of
`Λ'` with `t i ↦ t i (X ^ e) ^ b i` that have the property `GluesConjugates`: the two points meet in
the limit, as they do modulo a degenerate prime. This is the set of their restrictions to the
function field of `Λ`. The auxiliary function will vanish along it. Without a Galois degeneration a
large `Λ'` makes the set a small share of all expansions, and a small `Λ` keeps that function
small. -/
noncomputable def gluingBranches (le : 𝔮.functionField Λ ≤ 𝔮.functionField Λ') (e : ℕ)
    (b : Fin d → ℕ) : Finset (𝔮.functionField Λ →+* ℂ⸨X⸩) :=
  have finite : Set.Finite
      {χ | IsPuiseuxBranch e b 𝓜.t χ ∧ C.GluesConjugates e Λ' (χ ∘ 𝔮.generator Λ')} :=
    .subset finite_and_card_isPuiseuxBranch_le_finrank.1 fun _ ↦ And.left
  (finite.image (·.comp (IntermediateField.inclusion le).toRingHom)).toFinset

/-- The gluing branches are the restrictions of the branches of the function field of `Λ'` that lie
above the curve and glue conjugates. -/
theorem mem_gluingBranches {le : 𝔮.functionField Λ ≤ 𝔮.functionField Λ'} {b φ} :
    φ ∈ gluingBranches le e b ↔
      ∃ χ, (IsPuiseuxBranch e b 𝓜.t χ ∧ C.GluesConjugates e Λ' (χ ∘ 𝔮.generator Λ')) ∧
        χ.comp (IntermediateField.inclusion le).toRingHom = φ :=
  Finite.mem_toFinset _

/-- The gluing branches lie above the monomial curve through the generic point. -/
theorem isPuiseuxBranch_of_mem_gluingBranches {le : 𝔮.functionField Λ ≤ 𝔮.functionField Λ'} {b φ}
    (hφ : φ ∈ gluingBranches le e b) : IsPuiseuxBranch e b 𝓜.t φ := by
  obtain ⟨χ, ⟨branch, -⟩, rfl⟩ := mem_gluingBranches.1 hφ
  exact branch.comp _

end FamilyThroughPair

end PairChart

end UniformizedModel
