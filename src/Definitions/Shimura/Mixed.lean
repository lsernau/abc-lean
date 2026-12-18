import Definitions.Size.Coefficients
import Definitions.Shimura.LieLattice
import Definitions.Shimura.OptimalSubvariety

/-!
# Mixed Shimura varieties

A connected mixed Shimura variety in the sense of Pink is given here through the Lie algebra of its
group: a Lie algebra structure `P` on `ℤⁿ`, graded as `P₀ ⊕ P₁ ⊕ P₂` by a rational element `w`, the
parts of Hodge weights `0, -1, -2`. In a datum `P₁ ⊕ P₂` is the Lie algebra of the unipotent
radical. The domain `X ⊆ P_ℂ` is a connected component of the set of Hodge cocharacters, each given
by its derivative. The variety is `Γ \ X / u_ℂ`, for an arithmetic group `Γ` and a rational
subspace `u ⊆ P₂`. The bracket
`P₁ × P₁ → P₂` is asked to polarise `P₁`, which Pink does not ask; dividing by `u` makes up for
this. For `𝔤𝔰𝔭_2g` acting on the Heisenberg algebra `ℚ^2g ⊕ ℚ`, and suitable `Γ`, the variety is a
`𝔾ₘ`-torsor over the universal abelian variety if `u = 0`, and the universal abelian variety if
`u = P₂`. If `P = P₀`, then `w = 0` and the variety is pure. Subsets of the variety are given by
their preimages in `X`. Closed sets are cut out by automorphic forms of the type of Jacobi forms,
and special subvarieties come from rational subalgebras. The comparison with Pink's data is not
formalised; `Theorems.Sanity` has the torus and the datum of the universal elliptic curve as
examples.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990, ch. 2; Gao,
Towards the André–Oort conjecture for mixed Shimura varieties, 2017, §2.
-/

open Matrix Complex

noncomputable section

variable {n : ℕ}

/-- The part of degree `k` of the Lie algebra over the field `R`, for the rational element `w`: the
eigenspace of `ad w` for the eigenvalue `k`. -/
def LieLattice.gradedPart (L : LieLattice n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) :
    Set (Fin n → R) :=
  {x | L.ad R (fun i => w i) *ᵥ x = (k : R) • x}

/-- A Lie lattice with a grading `P = P₀ ⊕ P₁ ⊕ P₂` over `ℚ` by the eigenvalues of `ad w`. -/
structure GradedLieLattice (n : ℕ) extends LieLattice n where
  /-- The grading element. -/
  w : Fin n → ℚ
  /-- `ad w` is diagonalisable with eigenvalues among `0, 1, 2`. -/
  deg : toLieLattice.ad ℚ w * (toLieLattice.ad ℚ w - 1) * (toLieLattice.ad ℚ w - 2) = 0
  /-- The orthogonal complement of `w` in `P₀` for the Killing form centralises `P₂`. So `P₀` acts
  on `P₂` by scalars. -/
  cen : ∀ x ∈ toLieLattice.gradedPart w ℚ 0, x ⬝ᵥ toLieLattice.killing ℚ *ᵥ w = 0 →
    ∀ s ∈ toLieLattice.gradedPart w ℚ 2, toLieLattice.ad ℚ x *ᵥ s = 0

namespace GradedLieLattice

variable (P : GradedLieLattice n)

/-- The part `Pₖ` over the field `R`. -/
abbrev part (R : Type) [Field R] (k : ℕ) : Set (Fin n → R) := P.gradedPart P.w R k

/-- The real element `J` is a point of the underlying pure domain:
* it lies in `P₀`;
* on `P₀` the map `ad J` is diagonalisable with eigenvalues among `0, ± i`, and `1 + 2 (ad J)²` is a
  Cartan involution of the orthogonal complement of `w` in `P₀` for the Killing form;
* `2 ad J` is a complex structure on `P₁`, polarised by `χ ⁅·, ·⁆` for some linear form `χ`;
* it centralises `P₂`. -/
def IsPure (J : Fin n → ℝ) : Prop :=
  J ∈ P.part ℝ 0 ∧
  (∀ x ∈ P.part ℝ 0, (P.ad ℝ J ^ 3) *ᵥ x = -(P.ad ℝ J *ᵥ x) ∧
    (x ≠ 0 → x ⬝ᵥ P.killing ℝ *ᵥ (fun i => P.w i) = 0 →
      x ⬝ᵥ (P.killing ℝ * P.cartanInvolution J) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ P.part ℝ 1, ((4 : ℝ) • P.ad ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ P.ad ℝ v *ᵥ P.ad ℝ J *ᵥ v)) ∧
  ∀ s ∈ P.part ℝ 2, P.ad ℝ J *ᵥ s = 0

/-- The Hodge cocharacters `μ = exp (ad s) exp (ad v) (-i J - w / 2)` in `P_ℂ`, for a pure point
`J`, a real `v ∈ P₁` and a complex `s ∈ P₂`. The eigenspaces of `ad μ` define the Hodge filtration
of a mixed Hodge structure on `P`. The exponential series end where the degree exceeds `2`. -/
def hodgeCocharacters : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, P.IsPure J ∧ v ∈ P.part ℝ 1 ∧ s ∈ P.part ℂ 2 ∧
    μ = ((1 + P.ad ℂ s) * (1 + P.ad ℝ v + (2 : ℝ)⁻¹ • P.ad ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - P.w i / 2}

end GradedLieLattice

/-- A connected mixed Shimura datum with a lattice in its Lie algebra: a graded Lie lattice, a
rational subspace `u` of `P₂` that is divided out, and a base point that selects the domain. -/
structure MixedShimuraDatum (n : ℕ) extends GradedLieLattice n where
  /-- The subspace whose complex span is divided out. -/
  u : Submodule ℚ (Fin n → ℚ)
  /-- It lies in `P₂`. -/
  low : (u : Set (Fin n → ℚ)) ⊆ toGradedLieLattice.part ℚ 2
  /-- The base point, which selects a component of the Hodge cocharacters. -/
  base : Fin n → ℂ
  /-- The base point is a Hodge cocharacter. -/
  base_mem : base ∈ toGradedLieLattice.hodgeCocharacters

namespace MixedShimuraDatum

variable (D : MixedShimuraDatum n)

/-- The domain `X`: the connected component of the base point among the Hodge cocharacters. -/
def domain : Set (Fin n → ℂ) := connectedComponentIn D.hodgeCocharacters D.base

/-- The complex dimension of the domain: the dimension of the eigenspace of `ad μ` for `-1` at the
base point `μ`, the tangent space there. The variety `Γ \ X / u_ℂ` has dimension `dim X - dim u`. -/
def dim : ℕ := n - (D.ad ℂ D.base + 1).rank

/-- The subdomain `X ∩ U_ℂ` of a rational subspace `U` of the Lie algebra. -/
def subdomain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ D.domain | μ ∈ U.complexSpan}

/-- The datum has size at most `s`: this bounds the rank, the structure constants, and the heights
of the grading element and of a spanning set of `u`. -/
structure SizeLE (s : ℕ) : Prop extends D.toLieLattice.SizeLE s where
  /-- The entries of `w` have numerators and denominators at most `s`. -/
  w_le : HeightAtMost s D.w
  /-- `u` is spanned by vectors with such entries. -/
  u_le : D.u ≤ Submodule.span ℚ {x ∈ D.u | HeightAtMost s x}

/-- The real matrix `a` is an automorphism of the datum: an automorphism of the Lie algebra `P_ℝ`
that fixes `P₂` pointwise and maps the domain onto itself. -/
def IsRealAut (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ D.IsEndomorphism a ∧ (∀ s ∈ D.part ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' D.domain = D.domain

/-- The group of integral automorphisms: the invertible integer matrices that are automorphisms of
the datum. -/
def aut : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | D.IsRealAut (γ.1.map Int.cast)}
  one_mem' := by simp [IsRealAut, LieLattice.IsHom]
  mul_mem' := by
    rintro γ δ ⟨detγ, lieγ, fixγ, imageγ⟩ ⟨detδ, lieδ, fixδ, imageδ⟩
    rw [Set.mem_ofPred, Units.val_mul, map_mul_intCast]
    refine ⟨by simp [detγ, detδ], lieγ.mul lieδ, fun s hs => ?_, ?_⟩
    · rw [← mulVec_mulVec, fixδ s hs, fixγ s hs]
    · conv_rhs => rw [← imageγ, ← imageδ, Set.image_image]
      simp [Function.comp_def, ← map_mul_intCast]
  inv_mem' := by
    rintro γ ⟨-, lie, fix, image⟩
    have inv (R : Type) [CommRing R] : γ⁻¹.1.map (Int.cast : ℤ → R) * γ.1.map Int.cast = 1 :=
      (γ.map (Int.castRingHom R)).inv_mul
    refine ⟨det_ne_zero_of_right_inverse (inv ℝ), lie.of_mul_eq_one (mul_eq_one_comm.1 (inv ℝ)),
      fun s hs => ?_, ?_⟩
    · conv_lhs => rw [← fix s hs, mulVec_mulVec, inv, one_mulVec]
    · conv_lhs => rw [← image, Set.image_image]
      simp [Function.comp_def, inv, -coe_units_inv]

/-- The complex matrices with `n` rows and `dim X` columns, among them the frames. -/
abbrev FrameMatrix := Fin n → Fin D.dim → ℂ

/-- `B` is a frame at the point `μ` of the domain: its columns are a basis of the eigenspace of the
transpose of `ad μ` for `-1`, the cotangent space at `μ`. -/
def IsFrame (μ : Fin n → ℂ) (B : D.FrameMatrix) : Prop :=
  μ ∈ D.domain ∧ (D.ad ℂ μ)ᵀ * of B = -of B ∧ (of B).rank = D.dim

variable (Γ : Subgroup (GL (Fin n) ℤ))

/-- `Γ` is an arithmetic group: a subgroup of finite index of the integral automorphisms. It need
not be a congruence subgroup. -/
structure IsArithmetic : Prop where
  /-- The elements of `Γ` are automorphisms of the datum. -/
  le : Γ ≤ D.aut
  /-- The index of `Γ` in the group of all integral automorphisms is finite. -/
  isFiniteRelIndex : Γ.IsFiniteRelIndex D.aut

/-- `f` is an automorphic form for `Γ` of weight `k` and index `χ`, as a function of frames; its
values at other matrices play no part. Weight `k` means a section of the `k`-th power of the
canonical bundle (classical weight `2k` on the upper half-plane). The index is a rational linear
form, of which only the values on `P₂` matter, as for Jacobi forms. -/
structure IsForm (k : ℕ) (χ : Fin n → ℚ) (f : D.FrameMatrix → ℂ) : Prop where
  /-- `f` is holomorphic on the space of frames. -/
  holo : AnalyticOn ℂ f {B | ∃ μ, D.IsFrame μ B}
  /-- A change of basis `g` multiplies `f` by `(det g) ^ (-k)`: `f` is a section of the `k`-th power
  of the canonical bundle of `X`. -/
  wt : ∀ μ B, D.IsFrame μ B → ∀ g : Matrix (Fin D.dim) (Fin D.dim) ℂ, g.det ≠ 0 →
    f (of B * g) * g.det ^ k = f B
  /-- `f` is invariant under `Γ`, which pulls frames back by the transpose. -/
  inv : ∀ γ ∈ Γ, ∀ μ B, D.IsFrame μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of B) = f B
  /-- Pulling a frame back along the translation `exp (ad s)` by a complex `s ∈ P₂` multiplies `f`
  by `exp (2 π i χ(s))`. -/
  index : ∀ s ∈ D.part ℂ 2, ∀ μ B, D.IsFrame μ B →
    f ((1 + D.ad ℂ s)ᵀ * of B) = exp (2 * Real.pi * I * ((fun i => (χ i : ℂ)) ⬝ᵥ s)) * f B
  /-- `f` is bounded on each orbit of the real automorphisms: its invariant norm is bounded. On a
  modular curve and for `k > 0` this gives the cusp forms of classical weight `2 k`. -/
  bdd : ∀ μ B, D.IsFrame μ B → ∃ C : ℝ, ∀ a, D.IsRealAut a → ‖f ((a.map ofReal)ᵀ * of B)‖ ≤ C

/-- The equations of hypersurfaces of `Γ \ X / u_ℂ`: the functions with the same zeros in `X` as a
finite sum of automorphic forms of one weight whose indices agree on `u`. Only the zeros in `X` of
such a function matter, and the sum may vanish everywhere or nowhere. -/
def equations : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → D.FrameMatrix → ℂ),
    (∀ χ ∈ s, D.IsForm Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, D.IsFrame μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

/-- The equations of weight at most `δ`: as in `equations`, with the weight and the numerators and
denominators of the indices at most `δ`. -/
def equationsLE (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → D.FrameMatrix → ℂ),
    (∀ χ ∈ s, HeightAtMost δ χ ∧ D.IsForm Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, D.IsFrame μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

/-- `V ⊆ X` is the preimage of a Zariski closed subset of `Γ \ X / u_ℂ`: the common zero set of a
family of equations. -/
def IsZariskiClosed (V : Set (Fin n → ℂ)) : Prop :=
  ∃ T ⊆ D.equations Γ, V = {μ ∈ D.domain | ∀ F ∈ T, F μ = 0}

/-- `V ⊆ X` is the common zero set of a family of equations of weight at most `δ`. The weight is a
measure of the degree of a closed subset of `Γ \ X / u_ℂ` that needs no projective embedding. -/
def IsCutOutInWeight (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ T ⊆ D.equationsLE Γ δ, V = {μ ∈ D.domain | ∀ F ∈ T, F μ = 0}

/-- The points `μ` and `μ'` have the same image in `Γ \ X / u_ℂ`: `μ' = γ exp (ad s) μ` for some
`γ ∈ Γ` and `s ∈ u_ℂ`. -/
def OrbitEquivalent (μ μ' : Fin n → ℂ) : Prop :=
  ∃ γ ∈ Γ, ∃ s ∈ D.u.complexSpan, μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + D.ad ℂ s)) *ᵥ μ

/-- The preimage in `X` of the image of `Y ⊆ X` in `Γ \ X / u_ℂ`. -/
def saturation (Y : Set (Fin n → ℂ)) : Set (Fin n → ℂ) := {μ' | ∃ μ ∈ Y, D.OrbitEquivalent Γ μ μ'}

/-- `S ⊆ X` is the preimage of a special subvariety of `Γ \ X / u_ℂ`: of the image of a nonempty
subdomain `X ∩ U_ℂ`, for a rational subalgebra `U ⊇ u`. -/
def IsSpecial (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U, D.IsRationalSubalgebra U ∧ D.u ≤ U ∧ (D.subdomain U).Nonempty ∧
    S = D.saturation Γ (D.subdomain U)

/-- `V ⊆ X` is the preimage of a subvariety of `Γ \ X / u_ℂ`, an irreducible closed set. -/
protected abbrev IsSubvariety (V : Set (Fin n → ℂ)) : Prop :=
  Zariski.IsSubvariety (D.IsZariskiClosed Γ) V

/-- `W` is an optimal subvariety of `V` in `Γ \ X / u_ℂ`. -/
protected abbrev IsOptimal (V W : Set (Fin n → ℂ)) : Prop :=
  Zariski.IsOptimal (D.IsZariskiClosed Γ) (D.IsSpecial Γ) V W

/-- `W` is an atypical subvariety of `V` in `S`, all in `Γ \ X / u_ℂ`. -/
protected abbrev IsAtypical (S V W : Set (Fin n → ℂ)) : Prop :=
  Zariski.IsAtypical (D.IsZariskiClosed Γ) (D.IsSpecial Γ) S V W

end MixedShimuraDatum
