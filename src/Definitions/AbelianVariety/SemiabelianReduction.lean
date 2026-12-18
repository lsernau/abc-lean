import Definitions.AbelianVariety.FaltingsHeight

/-!
# Semi-abelian reduction

A semi-abelian variety is an extension of an abelian variety by a torus. A smooth model of an
abelian variety has semi-abelian (or semistable) reduction if the group law extends to it and the
neutral components of its closed fibres are semi-abelian. Over the integers of a number field there
is a related condition that does not mention tori: multiplication by `n` is quasi-finite on the
model.

Both conditions are hypotheses in `Theorems.FaltingsHeight`. No theorem here compares them, or
shows that a model of either kind exists.
-/

open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory

noncomputable section

/-- A group scheme over a ring `R`: a group object among schemes over `Spec R`. For a homomorphism
`f`, `f.hom.hom` is the morphism over `Spec R` and `f.hom.hom.left` the morphism of schemes. -/
abbrev GroupScheme (R : Type) [CommRing R] : Type 1 := Grp (Over (Spec (.of R)))

namespace GroupScheme

/-- The base change of a group scheme along a ring homomorphism. -/
abbrev baseChange {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) (G : GroupScheme R) :
    GroupScheme S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G

/-- The split torus `𝔾ₘʳ` over `R`, the spectrum of the group algebra of `ℤʳ`. -/
def splitTorus (R : Type) [CommRing R] (r : ℕ) : GroupScheme R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))

variable {k : Type} [Field k]

/-- A *torus*: a group scheme over `k` that becomes a split torus over an algebraic closure. -/
def IsTorus (T : GroupScheme k) : Prop :=
  ∃ r, Nonempty (baseChange (algebraMap k (AlgebraicClosure k)) T ≅ splitTorus _ r)

/-- The group scheme `G` is *semi-abelian*: it maps onto an abelian variety `B`, and the kernel, the
scheme-theoretic fibre over the origin `η`, is a torus `T`. The notion is meant for `G` locally of
finite type, as in its use below; then `G / T = B`, and `G` is smooth, connected and commutative. -/
def IsSemiabelian (G : GroupScheme k) : Prop :=
  ∃ (T : GroupScheme k) (B : AbelianVariety k) (i : T ⟶ G) (π : G ⟶ .mk B.toOver),
    IsTorus T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

/-- The group scheme `G` has an open semi-abelian subgroup, which is then its neutral component. -/
def HasSemiabelianComponent (G : GroupScheme k) : Prop :=
  ∃ (G₀ : GroupScheme k) (j : G₀ ⟶ G), IsOpenImmersion j.hom.hom.left ∧ IsSemiabelian G₀

end GroupScheme

namespace AbelianVariety.SmoothModel

open GroupScheme

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety k}

/-- The group law on the model given as last argument extends that of `A`: the identification of `A`
with the generic fibre is a homomorphism. -/
def IsLaw (𝒩 : SmoothModel A R) (_ : GrpObj (Over.mk 𝒩.hom)) : Prop :=
  ∃ φ : Grp.mk A.toOver ⟶ baseChange (algebraMap R k) (.mk (Over.mk 𝒩.hom)),
    φ.hom.hom.left ≫ pullback.fst _ _ = 𝒩.generic

/-- The model has *semi-abelian reduction*: the group law of `A` extends to it, and the neutral
component of each closed fibre is semi-abelian. Closed points of `Spec R` are given by surjections
of `R` onto fields. Fibres may be disconnected, so that both a semi-abelian scheme and the Néron
model of a semistable `A` qualify. -/
def HasSemiabelianReduction (𝒩 : SmoothModel A R) : Prop :=
  ∃ law : GrpObj (Over.mk 𝒩.hom), IsLaw 𝒩 law ∧
    ∀ (κ : Type) [Field κ] (e : R →+* κ), Function.Surjective e →
      HasSemiabelianComponent (baseChange e (.mk (Over.mk 𝒩.hom)))

/-- No fibre of the model is empty, and for each `n > 0` multiplication by `n` on `A` extends to a
locally quasi-finite (here quasi-finite) endomorphism of the model; `𝟙 ^ n` is the power in the
group of morphisms to `A`. For a Néron model over the integers of a number field this is equivalent
to semi-abelian reduction, as a power of `p` kills the unipotent part of a fibre over `p`. It does
not detect additive reduction in residue characteristic zero. -/
def HasQuasiFiniteMultiplication {L R : Type} [Field L] [CommRing R] [Algebra R L]
    {A : AbelianVariety L} (𝒩 : SmoothModel A R) : Prop :=
  Surjective 𝒩.hom ∧ ∀ n : ℕ, 0 < n → ∃ f : 𝒩.left ⟶ 𝒩.left, LocallyQuasiFinite f ∧
    f ≫ 𝒩.hom = 𝒩.hom ∧ 𝒩.generic ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.generic

end AbelianVariety.SmoothModel

end
