import Definitions.Shimura.LieLattice
import Definitions.Shimura.OptimalSubvariety

/-!
# Pure Shimura varieties

A connected pure Shimura variety is a quotient `Γ \ X` of a hermitian symmetric domain by a
congruence group; here any arithmetic group is allowed. It is given through the Lie algebra of the
adjoint group: a *datum* is a Lie algebra structure `𝔤` on `ℤⁿ` with a period point, `X ⊆ 𝔤_ℝ` is
the connected component of that point among the period points, and `Γ` has finite index in the
automorphisms of `𝔤` that preserve `X` (it may contain outer automorphisms). For `𝔰𝔩₂` the
domain is a copy of the upper half-plane.
Subsets of `Γ \ X` are given by their preimages in `X`. The Zariski closed sets are the common zero
sets of automorphic forms of bounded Petersson norm (cusp forms), after Baily and Borel; the special
subvarieties are the images of the subdomains `X ∩ U_ℝ` of rational subalgebras `U`. These
notions have their stated meaning only for arithmetic `Γ`. The comparison with Deligne's Shimura
data and with classical modular forms is not formalised; `Theorems.Sanity` has the modular curve
and Siegel space as examples.

Reference: Milne, Introduction to Shimura varieties, 2017, §§1-4.
-/

open Matrix Complex

noncomputable section

/-- A Lie lattice together with a period point, which selects a hermitian symmetric domain. It plays
the part of a connected adjoint Shimura datum with a lattice in its Lie algebra. Factors over `ℚ` of
compact type are allowed; they add nothing to the domain. -/
structure HermitianDatum (n : ℕ) extends LieLattice n where
  /-- The base point, which selects a component of the period points. -/
  base : Fin n → ℝ
  /-- The base point is a period point. -/
  base_mem : base ∈ toLieLattice.periodPoints

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- The hermitian symmetric domain `X` of the datum: the connected component of the base point in
the set of period points, a subset of `𝔤_ℝ`. -/
def domain : Set (Fin n → ℝ) := connectedComponentIn D.periodPoints D.base

/-- The complex dimension of the domain: half the rank of `ad y` at the base point `y`. -/
def dim : ℕ := (D.ad ℝ D.base).rank / 2

open Pointwise in
/-- The group of integral automorphisms of the datum: the automorphisms of the Lie lattice `ℤⁿ` that
map the domain onto itself. -/
def aut : Subgroup (GL (Fin n) ℤ) := D.autGroup ℤ ⊓ MulAction.stabilizer _ D.domain

/-- The subdomain `X ∩ U_ℝ`: the points of the domain that lie in the real span of the rational
subspace `U` of the Lie algebra. -/
def subdomain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) := {y ∈ D.domain | y ∈ U.realSpan}

/-- The complex matrices with `n` rows and `dim X` columns, among them the frames. -/
protected abbrev FrameMatrix := Fin n → Fin D.dim → ℂ

/-- `B` is a frame at the point `y` of the domain: its columns are a basis of the eigenspace of
`ad y` on `𝔤_ℂ` for the eigenvalue `i`, which has the dimension of `X`. For the complex structure
in which this subspace varies holomorphically with `y` it is the cotangent space at `y`. -/
protected def IsFrame (y : Fin n → ℝ) (B : D.FrameMatrix) : Prop :=
  y ∈ D.domain ∧ (D.ad ℝ y).map ofReal * of B = I • of B ∧ (of B).rank = D.dim

variable (Γ : Subgroup (GL (Fin n) ℤ))

/-- `Γ` is an arithmetic group: a subgroup of finite index of the integral automorphisms. -/
structure IsArithmetic : Prop where
  /-- The elements of `Γ` are automorphisms of the Lie lattice that preserve the domain. -/
  le : Γ ≤ D.aut
  /-- The index of `Γ` in the group of all of them is finite. -/
  isFiniteRelIndex : Γ.IsFiniteRelIndex D.aut

/-- `f` is an automorphic form of weight `k` for `Γ` with bounded Petersson norm, as a function of
frames: a section of the `k`-th power of the canonical bundle of `X`. For arithmetic `Γ` its values
at other matrices play no part, and these are classically the constants for `k = 0` and the cusp
forms for `k > 0`; for `𝔰𝔩₂`, the cusp forms of classical weight `2 k`. -/
protected structure IsForm (k : ℕ) (f : D.FrameMatrix → ℂ) : Prop where
  /-- `f` is holomorphic on the space of frames. -/
  holo : AnalyticOn ℂ f {B | ∃ y, D.IsFrame y B}
  /-- A change of basis `g` multiplies `f` by `(det g) ^ (-k)`. -/
  wt : ∀ y B, D.IsFrame y B → ∀ g : Matrix (Fin D.dim) (Fin D.dim) ℂ, g.det ≠ 0 →
    f (of B * g) * g.det ^ k = f B
  /-- `f` is invariant under `Γ`. -/
  inv : ∀ γ ∈ Γ, ∀ y B, D.IsFrame y B → f (γ.1.map (Int.cast : ℤ → ℂ) * of B) = f B
  /-- The invariant norm is bounded. Its square is `|f B|²` times the `k`-th power of the
  hermitian Gram determinant of `B` for the Killing form; the product depends only on the point. -/
  bdd : ∃ C : ℝ, ∀ y B, D.IsFrame y B →
    ‖f B‖ ^ 2 * ‖((of B)ᴴ * D.killing ℂ * of B).det‖ ^ k ≤ C

/-- `V ⊆ X` is the preimage of a Zariski closed subset of `Γ \ X`: the common zero set of a family
of forms. Cusp forms suffice: they cut out the boundary of the Baily–Borel compactification. -/
def IsZariskiClosed (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (D.FrameMatrix → ℂ), (∀ f ∈ T, ∃ k, D.IsForm Γ k f) ∧
    V = {y ∈ D.domain | ∀ f ∈ T, ∀ B, D.IsFrame y B → f B = 0}

/-- `V ⊆ X` is the common zero set of a family of forms (`HermitianDatum.IsForm`) of weight at most
`δ`. The weight is an intrinsic measure of the degree of a closed subset of `Γ \ X`. -/
def IsCutOutInWeight (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (D.FrameMatrix → ℂ), (∀ f ∈ T, ∃ k ≤ δ, D.IsForm Γ k f) ∧
    V = {y ∈ D.domain | ∀ f ∈ T, ∀ B, D.IsFrame y B → f B = 0}

/-- `S ⊆ X` is the preimage of a special subvariety of `Γ \ X`: the union of the `Γ`-translates of
a nonempty subdomain `X ∩ U_ℝ`, for a rational subalgebra `U`. Then `U_ℝ` is stable under the
Cartan involution at a point of the subdomain, so `U` is reductive, and the subdomain is that of a
Shimura subdatum. -/
protected def IsSpecial (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U, D.IsRationalSubalgebra U ∧ (D.subdomain U).Nonempty ∧ S = Γ.translates (D.subdomain U)

/-- `V ⊆ X` is the preimage of a subvariety of `Γ \ X`, an irreducible closed set. -/
protected abbrev IsSubvariety (V : Set (Fin n → ℝ)) : Prop :=
  Zariski.IsSubvariety (D.IsZariskiClosed Γ) V

/-- `W` is an optimal subvariety of `V` in `Γ \ X`. -/
protected abbrev IsOptimal (V W : Set (Fin n → ℝ)) : Prop :=
  Zariski.IsOptimal (D.IsZariskiClosed Γ) (D.IsSpecial Γ) V W

/-- `W` is an atypical subvariety of `V` in `S`, all in `Γ \ X`. -/
protected abbrev IsAtypical (S V W : Set (Fin n → ℝ)) : Prop :=
  Zariski.IsAtypical (D.IsZariskiClosed Γ) (D.IsSpecial Γ) S V W

end HermitianDatum
