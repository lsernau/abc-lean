import Definitions.Shimura.Mixed
import Definitions.Shimura.Pure

/-!
# Projective models of Shimura varieties

To speak of degrees, heights and fields of definition of subvarieties of a Shimura variety one needs
a *model*: an injective map of `Λ \ X` to projective space by automorphic forms, with image given
by equations and inequations over a number field. The image is locally closed and in general not
closed, so a model is quasi-projective; it is not asked to be a canonical model in Shimura's sense.
This file defines models of bounded size, pure and mixed, and the complexity of a pure special
subvariety. The group `Λ` is meant to be arithmetic. Sizes of equations are those of
`Definitions.Size.Coefficients`.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10.
-/

open Matrix MvPolynomial

variable {n : ℕ}

namespace HermitianDatum

variable (D : HermitianDatum n) (Λ : Subgroup (GL (Fin n) ℤ)) {r : ℕ}
  (θ : Fin r → D.FrameMatrix → ℂ)

/-- The nonzero multiples of the vectors `(θ₁(B), …, θ_r(B))`, for the frames `B` at points of `W`.
For forms of one weight without a common zero this is the affine cone over the image of `W` in
projective space, without its vertex. -/
protected def cone (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ y ∈ W, ∃ B, D.IsFrame y B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

/-- The forms `θ₁, …, θ_r` embed `Λ \ X` in projective space as a locally closed subvariety
with equations over `ℤ[ζ]`, all of size at most `R`. If `Λ` has torsion, special points need not be
algebraic in such a model: `(Δ², π Δ² j)` is one for the modular curve of level one. -/
structure IsModel (R : ℕ) (ζ : ℂ) : Prop where
  /-- There are at most `R` forms. -/
  card : r ≤ R
  /-- They are cusp forms of one weight `0 < k ≤ R`, and for each point every such form of weight
  `k j` is a quotient of homogeneous polynomials in them whose denominator is not zero there. With
  `sep`, for arithmetic `Λ`, the map is then an isomorphism onto its image. -/
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, D.IsForm Λ k (θ i)) ∧
    ∀ j f, D.IsForm Λ (k * j) f → ∀ x ∈ D.cone θ D.domain,
      ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧
        eval x Q ≠ 0 ∧ ∀ y B, D.IsFrame y B → f B * eval (θ · B) Q = eval (θ · B) P
  /-- They have no common zero. -/
  ne : 0 ∉ D.cone θ D.domain
  /-- They separate the orbits of `Λ`. -/
  sep : ∀ y ∈ D.domain, ∀ y' ∈ D.domain, D.cone θ {y} = D.cone θ {y'} → ∃ γ ∈ Λ, y' = γ • y
  /-- The number `ζ` is algebraic of size at most `R`. -/
  alg : AlgebraicOfSize R ζ
  /-- The image has equations and inequations over `ℤ[ζ]` of size at most `R`. -/
  eqn : IsLocallyClosedOfSize R ζ (D.cone θ D.domain)

/-- In the coordinates `θ` the set `V ⊆ X` has equations of size at most `b` over some `ℤ[η]`. -/
protected abbrev IsCutOutOfSize (b : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  IsCutOutOfSize D.domain (D.cone θ {·}) b V

/-- In the coordinates `θ` the set `V ⊆ X` has equations of degree at most `δ` over `K`. In a
model over `ℤ[ζ]` with `ζ ∈ K` the image of `V` is then defined over `K`. -/
protected abbrev IsCutOutOverField (K : IntermediateField ℚ ℂ) (δ : ℕ) (V : Set (Fin n → ℝ)) :
    Prop :=
  IsCutOutOverField D.domain (D.cone θ {·}) K δ V

/-- `S` is the union of the `Λ`-translates of a subdomain `X ∩ U_ℝ`, for a rational subalgebra `U`
spanned by integer vectors with entries at most `ω` in absolute value. For nonempty `S` this says
that it is a special subvariety of complexity at most `ω`; there are finitely many such. The
complexity is measured by generators of `U`, not by discriminants or degrees. -/
def ComplexityAtMost (ω : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (a i).natAbs ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    D.IsRationalSubalgebra U ∧ S = Λ.translates (D.subdomain U)

end HermitianDatum

namespace MixedShimuraDatum

variable (D : MixedShimuraDatum n) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ]
  (θ : (Fin n → ℂ) → κ → ℂ)

/-- The nonzero multiples of the vectors `θ μ` with `μ ∈ W`. If `θ` has no zero, this is the affine
cone over the image of `W` in projective space, without its vertex. -/
def cone (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

/-- The homogeneous coordinates `θ` map `Λ \ X` bijectively onto a locally closed subvariety of
projective space, with data of size at most `R`. The subspace `u` is not divided out. Unlike in the
pure case the map is not asked to be an immersion. Special points need not be algebraic in such a
model: `(1, π z)` is one for the torus `ℂˣ`. -/
structure IsModel (R : ℕ) : Prop where
  /-- There are at most `R` coordinates. -/
  card : Fintype.card κ ≤ R
  /-- For each point `μ₁` they are proportional to automorphic forms of one weight `k ≤ R` and of
  indices of height at most `R`, by a factor that is not zero at `μ₁`. -/
  form : ∀ μ₁ ∈ D.domain, ∃ k ≤ R, ∃ (χ : κ → Fin n → ℚ) (f : κ → D.FrameMatrix → ℂ),
    (∀ i, HeightAtMost R (χ i) ∧ D.IsForm Λ k (χ i) (f i)) ∧
      ∀ μ B, D.IsFrame μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  /-- They have no common zero. -/
  ne : 0 ∉ cone θ D.domain
  /-- They separate the orbits of `Λ`. -/
  sep : ∀ μ ∈ D.domain, ∀ μ' ∈ D.domain, cone θ {μ} = cone θ {μ'} → ∃ γ ∈ Λ, μ' = γ • μ
  /-- The preimage of a closed subset of `Λ \ X / u_ℂ` is cut out by polynomials in them. -/
  cl : ∀ V, D.IsZariskiClosed Λ V → ∃ 𝒢 : Set (MvPolynomial κ ℂ),
    V = {μ ∈ D.domain | ∀ P ∈ 𝒢, ∀ x ∈ cone θ {μ}, eval x P = 0}
  /-- The image has equations and inequations over some `ℤ[ζ]`, all of size at most `R`. -/
  eqn : ∃ ζ, AlgebraicOfSize R ζ ∧ IsLocallyClosedOfSize R ζ (cone θ D.domain)

/-- In the coordinates `θ` the set `V ⊆ X` has equations of size at most `b` over some `ℤ[η]`. -/
protected abbrev IsCutOutOfSize (b : ℕ) (V : Set (Fin n → ℂ)) : Prop :=
  IsCutOutOfSize D.domain (cone θ {·}) b V

end MixedShimuraDatum
