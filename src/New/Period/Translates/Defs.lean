import New.Period.Translates.Determinant.Liouville
import Lib.Hermitian.Automorphism.FixedVectors
import New.Period.Translates.AuxiliaryForms.Main
import Lib.Hermitian.Datum.ExtensionComponent
import Lib.Hermitian.Datum.ExtensionAut
import Lib.Hermitian.Slice.Commutant
/-!
# The determinant method on Hecke translates: definitions

This folder is the transcendence part of step 16, *Large orbits*. There the complexity of an
algebraic point `y` is bounded through the denominator of the projection onto `U = [mt, mt]`, its
derived Mumford–Tate algebra; the folder `Denominator` turns a large denominator into many lattices
of a special kind, and this folder shows that there are few. Take a point `x` isogenous to `y`
modulo a prime `p` and a Hodge class `m` at `x` (`ToralMark`), and consider lattices in which the
Galois conjugates of `m` are nearly integral (`IsShift`). An interpolation determinant shows that
among many of them two differ by a rational map `β` that moves `y` inside a subdomain whose Lie
algebra `V` nearly commutes with these conjugates. For a suitable `m`, Lie theory then shows that
the two lattices agree on a given simple ideal (`ToralMark.hasFewLattices`, in
`FewLattices.Main`). The reading order is `AuxiliaryForms` (functions whose jets have small height),
`Determinant`, this file, `Components` and `Mark` (the classes `m`), `SliceIsogeny` (the map `β`),
`FarFromCommuting` (the Lie theory) and `FewLattices`. This file is the overview; marks and shifts
are defined in `Mark`, and only `HasRationalLattice` and `IsFarFromCommuting` here.

The model is `𝔤 = 𝔰𝔩₂`, with `y` an elliptic curve `E` over `ℚ` without complex multiplication and
`x` the canonical lift of an ordinary reduction. Let `m` be the projection onto the line of
`2 π - a_p`, for the Frobenius `π`. An isogeny `E → E'` over `ℚ` of degree prime to `p` gives the
lattice of traceless endomorphisms of the Tate module of `E'`. The conjugates of `π` act on this
module, so in the lattice those of `m` have the small denominator `a_p² - 4 p`. Only `V = 0` and
`V = 𝔰𝔩₂` are normalised by `y`, and `𝔰𝔩₂` does not commute with `m` modulo large primes. So `β`
fixes `y`, hence `β = 1`: there are few such `E'`.

The determinant counts linear conditions for forms to vanish at translates, sorted by residues
modulo a prime `r` (`SliceIsogeny.DeterminantOnPowers`). If `V` does not commute with the conjugates
of `m` modulo `r`, the translates of `y` impose at least half of a total. Those of a Hecke image `z`
of `x` keep a conjugate of `m` and impose about the total over `r`. Zeros pass from the `z` to `y`,
so `total ≲ count y ≤ 2 count z ≲ total / r` for some `z`, which is false for large `r`.

`D` is a Lie algebra `𝔤` on `ℤⁿ` with its hermitian symmetric domain, and `T` a tower of projective
models of the congruence quotients. From here on `X` is not a domain but a Weil restriction:
`X.datum` is `𝔤 ⊗ F` viewed over `ℚ`, for the totally real number field `F = X.F`.
Scalars are extended because the matrices made from a torus that fixes `x` have entries in `F`. Also
`𝔤 ⊗ F ⊗ ℝ` is a product of copies of `𝔤_ℝ`, so a map between two factors, like the graph of an
isogeny, can be a Hodge class.

## Glossary

* *scale* (`GrowthScale`): increasing sequences `τ.dim s ≤ τ s` of integers; a step from `s` to
  `s + 1` allows raising `τ s` to the power `τ.dim s`. Effective bounds count steps. The scale `σ`
  bounds the constants of the tower, and `τ s` is in use a polynomial in the degree and height of
  `y`.
* *small*, *crude*: at most a term `τ s`, at most `2 ^ τ s`.
* *denominator* `d` of an adelic matrix `g` (`HasDenominator`): `d g` and `d g⁻¹` are integral. The
  *lattice* of `g` is `g⁻¹ ℤ̂ⁿ`.
* *marking*: an automorphism `u` of `𝔤 ⊗ 𝔸_f` by which an automorphism `φ` of `ℂ` acts on level
  structures; `T.Marking φ x' x u` says that `φ` carries `x'` to `x` in this way. Markings lie in
  the group `T.K`, and those from `y` to itself form the Galois image (`galoisImage`).
* *lift*: the point `x`. Forms that vanish to high order at Hecke images of `x` are divisible by a
  high power of `p` at `y` (`TransfersVanishing`).
* *mark*: the Hodge class `m`, a rational matrix on `𝔤 ⊗ F` made from a torus that fixes `x`
  (`ToralMark`, in `Mark`). It has nothing to do with markings.
* *shift* (`IsShift`): an adelic matrix on `𝔤 ⊗ F` with the lattice of a rational automorphism (a
  Hecke map), in which the Galois conjugates of the mark have a small denominator.
* *slice*: the part of the domain in `z + V_ℝ`, for a rational subalgebra `V` normalised by the
  point `z`.
* *slice isogeny* (`IsSliceIsogeny`): a rational automorphism `β` that matches the lattices of two
  shifts, such that the algebra generated from `(β - 1) U` (`displacementAlgebra`) nearly commutes
  with the mark. It arises by moving `y` inside a slice whose direction nearly commutes with it.
* *two translates lemma* (`exists_isSliceIsogeny`): among many shifts two differ by a slice isogeny.
* `V` is *far from commuting* with a set of `r`-adic matrices (`IsFarFromCommuting`): a uniform way
  to say that `V` commutes with none of them modulo `r`.
* *two values* (`HasTwoValues`, in `FarFromCommuting.Criterion`): a condition on a matrix, stronger
  than having two eigenvalues `1` and `c`, that keeps `U` from commuting with it.
* *envelope* (`IsEnvelope`): a rational semisimple algebra `M ⊇ U` that can stand in for `U`.

Later files define *block* (`HasBlock`), *toral* (`IsToral`), *adapted* (`IsAdapted`) and *pole*
(`HasPoleAt`).
-/

open Matrix Matrix.GeneralLinearGroup Submodule

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

variable (D) in
/-- The lattice `G⁻¹ ℤ̂ⁿ` of the adelic matrix `G` is the lattice `a⁻¹ ℤ̂ⁿ` of a rational
automorphism `a` of the domain, that is, `a G⁻¹ ∈ GL(ℤ̂)`. -/
def HasRationalLattice (G : GL (Fin n) FiniteAdele) : Prop :=
  ∃ a ∈ D.rationalGroup, FiniteAdele.HasDenominator 1 (toAdelic a * G⁻¹)

/-- An element of `GL(ℤ̂)` has the standard lattice. -/
theorem HasRationalLattice.of_hasDenominator {κ} (integral : FiniteAdele.HasDenominator 1 κ) :
    D.HasRationalLattice κ :=
  ⟨1, one_mem _, by simpa only [map_one, one_mul] using integral.inv⟩

/-- If `G` has the lattice of a rational automorphism and `g` is a limit of rational automorphisms,
then `G g` has the lattice of a rational automorphism. -/
theorem HasRationalLattice.mul_right {G g} (rational : D.HasRationalLattice G)
    (mem : g ∈ D.adelicClosure) : D.HasRationalLattice (G * g) := by
  -- With `a G⁻¹` integral, write `(a g)⁻¹ = b c` with a rational `b` and an integral `c`. Take
  -- `b⁻¹`.
  obtain ⟨a, ha, integral⟩ := rational
  obtain ⟨b, c, hc, eq⟩ :=
    exists_eq_toAdelicClosure_mul (D.toAdelicClosure ⟨a, ha⟩ * ⟨g, mem⟩)⁻¹ one_pos
  replace eq : (toAdelic a * g)⁻¹ = toAdelic b.1 * c := congr($eq.1)
  have factor : toAdelic b.1⁻¹ * (G * g)⁻¹ = c * (toAdelic a * G⁻¹) := by
    simp [← inv_mul_eq_of_eq_mul eq, mul_assoc]
  exact ⟨b.1⁻¹, inv_mem b.2, factor ▸ integral.mul_left_of_mem hc⟩

section

variable {r : ℕ} [Fact r.Prime] {V : Submodule ℚ (Fin n → ℚ)}
  {𝒪 : Set (Matrix (Fin n) (Fin n) ℚ_[r])}

open PadicInt in
variable (D V 𝒪) in
/-- The subspace `V` is *far from commuting* with the integral `r`-adic matrices `m ∈ 𝒪`: modulo `r`
its group does not lie in the centraliser of any of them, for a reason that is uniform in `m`. The
definition asks for finitely many `g t ∈ GL_n(ℤ_r)` in the group generated by the `exp (ad e)`,
`e ∈ V ⊗ ℚ_r` nilpotent, whose residues have the `r`-th power `1`, a representation `ρ` of
`GL_n(𝔽_r)`, and a subspace `W` in which only zero is fixed by all `g t`, while the
centraliser of the residue of each `m` fixes a nonzero vector of `W`. The number of the `g t` times
the dimension of `ρ` is at most `k`.
For example `V = 𝔰𝔩₂` is far from commuting with `m = ad H` for odd `r`, as
`exp (ad E) H = H - 2 E`: let `GL_n` act on matrices by conjugation, and take the line `W` of `m`.

Why one space for all `m`? In use `𝒪` holds the Galois conjugates of the mark, and which one matters
varies. A tuple of group elements maps `W` into a power of the space of `ρ`; a linear form that
kills the graph is a *colour* of the tuple, and serves for all `m` at once
(`MonoidHom.colourSpace`). The tuples have at most `k` members, and the determinant method has `k`
in the exponent, so `k` must be bounded. In `FarFromCommuting.Minors` the vector for `m` lists
products of minors of `m`. -/
def IsFarFromCommuting (k : ℕ) : Prop :=
  ∃ (θ A : Type) (_ : Fintype θ) (_ : Fintype A)
    (ρ : Representation (ZMod r) (GL (Fin n) (ZMod r)) (A → ZMod r))
    (W : Submodule (ZMod r) (A → ZMod r)) (g : θ → GL (Fin n) ℤ_[r]),
    Fintype.card (θ × A) ≤ k ∧
    (∀ t, (g t).map (algebraMap _ ℚ_[r]) ∈ D.elementaryGroup (V.piBaseChange _) ∧
      (g t).map toZMod ^ r = 1) ∧
    (∀ w ∈ W, (∀ t, ρ ((g t).map toZMod) w = w) → w = 0) ∧
    ∀ m : Matrix _ _ ℤ_[r], m.map (algebraMap _ _) ∈ 𝒪 →
      ∃ w ∈ W, w ≠ 0 ∧ ∀ h, Commute h.1 (m.map toZMod) → ρ h w = w

/-- The property persists for a larger space, fewer matrices and a larger bound. -/
theorem IsFarFromCommuting.anti {k k' V' 𝒪'} (moves : D.IsFarFromCommuting V 𝒪 k) (V_le : V ≤ V')
    (subset : 𝒪' ⊆ 𝒪) (le : k ≤ k') : D.IsFarFromCommuting V' 𝒪' k' :=
  have ⟨θ, A, _, _, ρ, W, g, card, elementary, free, marks⟩ := moves
  ⟨θ, A, _, _, ρ, W, g, card.trans le,
    fun t ↦ (elementary t).imp_left (D.elementaryGroup_mono (piBaseChange_mono V_le) ·), free,
    fun m hm ↦ marks m (subset hm)⟩

end

namespace CongruenceTower

/-- For `u` in the group of the tower, such as a marking, `u ⊗ 1` is integral on `𝔤 ⊗ F`. -/
theorem hasDenominator_extendHom {T : D.CongruenceTower} {X : D.WeilRestriction} (u : T.K) :
    FiniteAdele.HasDenominator 1 (X.extendHom _ u.1) :=
  FiniteAdele.hasDenominator_of_mem_congruenceSubgroup <|
    X.extendHom_mem_adelicLevel u.2.2

end CongruenceTower

end HermitianDatum
