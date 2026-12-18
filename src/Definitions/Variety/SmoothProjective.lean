import Definitions.Variety.GeneralType

/-!
# Smooth projective varieties given by their ideals

A closed subvariety `X` of `ℙ^(N-1)` over a field `K` is given by its homogeneous ideal `I` in `N`
variables. `IsSmoothVariety n d I` says that `X` is smooth, geometrically integral, of dimension `n`
and cut out by forms of degree `d`, and `HasSmoothReduction` that it stays smooth modulo a prime.
Birational notions are read off a generic point `x` of `X` with coordinates in the function field
`R` (`IsGenericZero`). As `X` is proper, each valuation ring of `R` over `K` has a centre on `X`,
and each point is such a centre; so `X` is determined by the local rings at the centres
(`localRing`). This gives `Isomorphic`. The canonical class may be big (`IsOfGeneralType`, a
birational notion, meant for characteristic zero), semiample (`HasSemiampleCanonicalClass`) or ample
(`IsCanonicallyPolarised`).

The notions after `IsSmoothVariety` are meant for ideals that satisfy it; for `⊤`, the empty
variety, the conditions on tangent spaces and on generic points are void. The datum is that of
`ProjVariety`, unbundled so that ideals can be moved, reduced and counted. On a smooth projective
variety in characteristic zero a pluricanonical form that is regular at the prime divisors is
regular at all discrete valuation rings, so the two ways to say it in
`Definitions.Variety.GeneralType` agree.

Used by `Theorems.ShafarevichVarieties`.
-/

open MvPolynomial NumberField IsDedekindDomain

namespace ProjectiveIdeal

variable {N N' : ℕ}

section Ring

variable {A : Type} [CommRing A] (I : Ideal (MvPolynomial (Fin N) A))

/-- The saturation of `I` with respect to the irrelevant ideal `(X₁, …, X_N)`: the polynomials that
a power of each variable multiplies into `I`. For homogeneous `I` it is the largest homogeneous
ideal that defines the same closed subscheme of projective space; it is `⊤` for the empty one. -/
def saturation : Ideal (MvPolynomial (Fin N) A) where
  carrier := {f | ∀ l, ∃ e : ℕ, X l ^ e * f ∈ I}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' {f g} hf hg l := by
    obtain ⟨a, ha⟩ := hf l
    obtain ⟨b, hb⟩ := hg l
    refine ⟨a + b, ?_⟩
    convert I.add_mem (I.mul_mem_left (X l ^ b) ha) (I.mul_mem_left (X l ^ a) hb) using 1
    ring
  smul_mem' c f hf l := (hf l).imp fun _ mem ↦ by
    simpa only [smul_eq_mul, mul_left_comm c] using I.mul_mem_left c mem

/-- The Zariski tangent space, at a point `x` with coordinates in a field `k` over `A`, of the base
change to `k` of the affine cone `V(I)`: the vectors that the differentials at `x` of all `f ∈ I`
annihilate. It is meant for zeros `x` of `I`. -/
noncomputable def coneTangentSpace {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) :
    Submodule k (Fin N → k) :=
  ⨅ f ∈ I, LinearMap.ker (∑ i, eval₂ φ x (pderiv i f) • LinearMap.proj i : (Fin N → k) →ₗ[k] k)

/-- All fibres of the projective scheme of `I` over `A` have tangent spaces of dimension `n`: at
each nonzero zero of `I`, over any field, the tangent space of the cone has dimension `n + 1`. If
the fibres have pure dimension `n`, this is the Jacobian criterion for their smoothness. It is meant
for homogeneous `I`, and it holds for every `n` if the scheme is empty. -/
def HasTangentDimension (n : ℕ) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    Module.finrank k (coneTangentSpace I φ x) = n + 1

end Ring

variable {K R : Type} [Field K] [Field R] [Algebra K R]

/-- `I` is the homogeneous ideal of a smooth, geometrically integral closed subvariety of dimension
`n` of `ℙ^(N-1)` over `K` that is cut out, as a scheme, by forms of degree `d`. Each such variety is
cut out in all large degrees `d`. -/
structure IsSmoothVariety (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop where
  /-- `I` is the saturation of the ideal of its forms of degree `d`; so it is homogeneous. -/
  eq_saturation : I = saturation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d})
  /-- The variety is integral (and not empty) over the algebraic closure. -/
  isPrime : (saturation (I.map (map (algebraMap K (AlgebraicClosure K))))).IsPrime
  /-- All tangent spaces have dimension `n`. At the generic point this says that the dimension is
  `n`, and then at the other points that they are smooth. -/
  hasTangentDimension : HasTangentDimension I n

/-- The `n`-dimensional variety of `I` over a number field has good reduction at the prime `v`, as
an embedded variety: after a linear change of coordinates `g` over `K`, its closure in projective
space over the valuation ring of `v` is smooth. The closure is cut out by the `v`-integral members
of the moved ideal; it is flat, so its fibres have dimension `n`. This asks more than an abstract
smooth model. The empty variety counts as having good reduction. -/
def HasSmoothReduction [NumberField K] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) K))
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ g : GL (Fin N) K, HasTangentDimension
    ((I.map (aeval (R := K) g.val.toMvPolynomial)).comap
      (map (v.valuation K).valuationSubring.subtype)) n

/-- `x` is a generic point of the variety of `I` and `R` is its function field: the forms that
vanish at `x` are those of `I`, and the ratios of the coordinates generate `R` over `K`. It is
meant for a homogeneous prime other than the irrelevant ideal, which has the junk zero `x = 0`. -/
def IsGenericZero (I : Ideal (MvPolynomial (Fin N) K)) {R : Type} [Field R] [Algebra K R]
    (x : Fin N → R) : Prop :=
  (∀ (f : MvPolynomial (Fin N) K) (m : ℕ), f.IsHomogeneous m → (f ∈ I ↔ aeval x f = 0)) ∧
    IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤

/-- The varieties of `I` and `J`, in the same projective space, are birational over `K`: one field
is the function field of both. -/
def Birational (I J : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x x' : Fin N → R),
    IsGenericZero I x ∧ IsGenericZero J x'

section LocalRings

variable (K)

/-- The local ring, inside `R`, of the projective variety over `K` with generic point `x` at the
centre of the valuation ring `O ⊇ K`: the quotients `f(x) / g(x)` of forms of one degree where `g`
does not vanish at the centre, read in a chart `x l ≠ 0` that contains the centre. It is empty if
`x = 0`. -/
def localRing (x : Fin N → R) (O : ValuationSubring R) : Set R :=
  {a | ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ) (l : Fin N),
    f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ x l ≠ 0 ∧ (∀ j, x j / x l ∈ O) ∧
      O.valuation (aeval x g / x l ^ m) = 1 ∧ a = aeval x f / aeval x g}

/-- The projective varieties over `K` with generic points `x` and `x'` in `R` have the same local
ring at the centre of each valuation ring over `K`: the correspondence `x ↦ x'` is an isomorphism
of varieties. -/
def SameLocalRings (x : Fin N → R) (x' : Fin N' → R) : Prop :=
  ∀ O : ValuationSubring R, O.IsOver K → localRing K x O = localRing K x' O

/-- `ψ` lists regular `m`-canonical forms `ψᵢ (dz₁ ∧ ⋯ ∧ dzₙ)^m`, for some `m > 0`, that have no
common zero on the smooth `n`-dimensional variety with generic point `x`. Here `z` is a
transcendence basis of `R` with dual derivations `D`. At the centre of each `O` some form does not
vanish: for all functions `uⱼ` of the local ring, the coefficient `det (Dₖ uⱼ) ^ m` of
`(du₁ ∧ ⋯ ∧ duₙ)^m` is `ψᵢ` times an element of `O`. -/
def GeneratesPluricanonical (n : ℕ) (x : Fin N → R) (ψ : Fin N' → R) : Prop :=
  ∃ (z : Fin n → R) (D : Fin n → Derivation K R R) (m : ℕ),
    IsTranscendenceBasis K z ∧ (Matrix.of fun i j ↦ D i (z j)) = 1 ∧ 0 < m ∧
    (∀ i, FunctionField.IsRegularCoefficient D m (ψ i)) ∧
    ∀ O : ValuationSubring R, O.IsOver K →
      ∃ i, ∀ u : Fin n → R, (∀ j, u j ∈ localRing K x O) →
        O.valuation (Matrix.of fun k j ↦ D k (u j)).det ^ m ≤ O.valuation (ψ i)

end LocalRings

/-- The varieties of `I` and `J`, in the same projective space, are isomorphic over `K` as abstract
varieties: one field is the function field of both, with the same local rings. -/
def Isomorphic (I J : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x x' : Fin N → R),
    IsGenericZero I x ∧ IsGenericZero J x' ∧ SameLocalRings K x x'

/-- The variety of `I` is of general type: its function field is. This is void for an ideal without
generic point; a homogeneous prime ideal has one. -/
def IsOfGeneralType (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsGenericZero I x →
    FunctionField.IsGeneralType K R

/-- The canonical class of the smooth `n`-dimensional variety of `I` is semiample: for some `m > 0`
the regular `m`-canonical forms have no common zero. A surface of general type has this property if
and only if it is minimal (Mumford). This is void for an ideal without generic point. -/
def HasSemiampleCanonicalClass (n : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsGenericZero I x →
    ∃ (r : ℕ) (ψ : Fin r → R), GeneratesPluricanonical K n x ψ

/-- The canonical class of the smooth `n`-dimensional variety of `I` is ample: for some `m > 0`
there are regular `m`-canonical forms without common zero that map the variety isomorphically onto
its image in projective space. This is void for an ideal without generic point. -/
def IsCanonicallyPolarised (n : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsGenericZero I x →
    ∃ (r : ℕ) (ψ : Fin r → R), GeneratesPluricanonical K n x ψ ∧ SameLocalRings K x ψ

end ProjectiveIdeal
