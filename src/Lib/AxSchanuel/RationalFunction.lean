import Lib.CommAlg.Localization.HomOn
import Lib.Field.Automorphism.Galois
import Lib.Field.Transcendence.Derivation
import Lib.Field.Transcendence.Dimension
import Lib.LinearAlgebra.BaseChange.MatrixSpan
import Lib.LinearAlgebra.Rank.Basic

/-!
# Rational functions on a group of matrices

This file builds the ring of functions on the Zariski closure of a group of matrices without
constructing the closure. Let `τ` be a representation of a group `G` by complex matrices, and `M` a
commutative complex algebra. The ring `Monodromy.RationalFunction M τ` consists of the functions
`G → M` that are quotients of polynomials in the entries of `τ γ⁻¹`, with coefficients in `M`, by
such polynomials with invertible values. They stand for functions on the Zariski closure of `τ G`,
extended to `M`, and the matrix of entries (`developingMatrix`) for its generic point. Right
translations of `G` and homomorphisms and derivations of `M` act on them.

Main results. If the closure is irreducible and `M` is a domain, the rational functions form a
domain. The image of some subgroup of finite index has an irreducible closure
(`Monodromy.exists_finiteIndex_hasIrreducibleClosure`): take the identity component for the Zariski
topology. Algebraic independence of entries passes from any nonzero `M` to all
(`algebraicIndependent_of_nontrivial`). In `Lib.AxSchanuel.Orbit`, `τ` is a monodromy representation
and `M` a ring of holomorphic functions.
-/

open Function Matrix Module Set

/-- A derivation that preserves a subalgebra `s` preserves the set of those `a` with `d a ∈ s` for
some `d` in a submonoid `N` of `s`. -/
theorem Derivation.apply_mem_saturation {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k S] [Algebra R S] (D : Derivation k S S) {s : Subalgebra R S} {N} (le)
    (keeps : ∀ a ∈ s, D a ∈ s) : ∀ a ∈ s.saturation N le, D a ∈ s.saturation N le := by
  rintro a ⟨d, hd, mem⟩
  have eq : d * d * D a = d * D (d * a) - d * a * D d := by simp [mul_add, mul_assoc]
  exact ⟨d * d, mul_mem hd hd, mem_of_eq_of_mem eq <|
    sub_mem (mul_mem (le hd) (keeps _ mem)) (mul_mem mem (keeps _ (le hd)))⟩

open Pointwise TopologicalSpace in
/-- **The identity component.** A group with a noetherian topology for which the left translations
are continuous, such as a Zariski topology, has an irreducible subgroup of finite index. The
subgroup is not stated to be closed, normal or the component of `1`. -/
theorem exists_finiteIndex_isIrreducible (G : Type*) [Group G] [TopologicalSpace G]
    [NoetherianSpace G] [ContinuousConstSMul G G] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsIrreducible (H : Set G) := by
  -- The group permutes the finitely many irreducible components, so the stabiliser `H` of a
  -- component `Y` through `1` has finite index.
  let Y := irreducibleComponent (1 : G)
  have hY : Y ∈ irreducibleComponents G := irreducibleComponent_mem_irreducibleComponents 1
  have finite := NoetherianSpace.finite_irreducibleComponents (α := G)
  have translate (g : G) : g • Y ∈ irreducibleComponents G := by
    rw [← preimage_smul_inv]
    exact preimage_mem_irreducibleComponents hY (Homeomorph.smul g⁻¹).isOpenEmbedding
      ⟨1, mem_irreducibleComponent, g, inv_mul_cancel g⟩
  let H := MulAction.stabilizer G Y
  have index : H.index ≠ 0 := by
    rw [MulAction.index_stabilizer]
    exact ncard_ne_zero_of_mem (MulAction.mem_orbit_self Y)
      (finite.subset (range_subset_iff.2 translate))
  -- Each `g` lies in the component `g Y`. So `H` lies in `Y` and holds the points that are on no
  -- other component. These are dense in `Y`.
  have mem (g : G) : g ∈ g • Y := ⟨1, mem_irreducibleComponent, mul_one g⟩
  have inside : (H : Set G) ⊆ Y := fun h (fixes : h • Y = Y) ↦ fixes.subset (mem h)
  have holds : (⋃₀ (irreducibleComponents G \ {Y}))ᶜ ⊆ H :=
    compl_subset_comm.1 fun g moves ↦ ⟨_, ⟨translate g, moves⟩, mem g⟩
  have dense : closure H = Y := (closure_minimal inside isClosed_irreducibleComponent).antisymm <|
    (closure_sUnion_irreducibleComponents_sdiff_singleton finite Y hY).ge.trans (closure_mono holds)
  refine ⟨H, ⟨index⟩, ?_⟩
  rw [← isIrreducible_iff_closure, dense]
  exact hY.1

noncomputable section

/-- A complex matrix as a matrix of constants of `L`. -/
abbrev Matrix.const (L : Type) {n : Type} [CommRing L] [Algebra ℂ L] [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →ₐ[ℂ] Matrix n n L :=
  (Algebra.ofId ℂ L).mapMatrix

open MvPolynomial in
/-- Left multiplication by a matrix `a` acts on the matrix entries by a linear substitution `T`. -/
theorem Matrix.exists_aeval_uncurry_mul {R n : Type} [CommRing R] [Fintype n] (a : Matrix n n R) :
    ∃ T : MvPolynomial (n × n) R →ₐ[R] MvPolynomial (n × n) R,
      ∀ (b : Matrix n n R) P, aeval (uncurry b) (T P) = aeval (uncurry (a * b)) P := by
  refine ⟨aeval fun k ↦ ∑ l, C (a k.1 l) * X (l, k.2), fun b P ↦ ?_⟩
  simp only [comp_aeval_apply, map_sum, map_mul, aeval_C, aeval_X]
  rfl

namespace Monodromy

variable {G n ι M M' : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing M] [Algebra ℂ M]
  [CommRing M'] [Algebra ℂ M'] (τ : G →* Matrix n n ℂ)

variable (M) in
/-- The function `γ ↦ P (τ γ⁻¹)` given by a polynomial `P` in the matrix entries with coefficients
in `M`. The inverse appears because `γ` acts on functions on a covering space by composition with
`γ⁻¹`. -/
abbrev polynomialFunction : MvPolynomial (n × n) M →ₐ[M] G → M :=
  .pi fun γ ↦ MvPolynomial.aeval (uncurry (Matrix.const M (τ γ⁻¹)))

variable (M) in
/-- The polynomials in the matrix entries with coefficients in `M`, as functions on the group. -/
abbrev polynomials : Subalgebra M (G → M) := (polynomialFunction M τ).range

variable (M) in
/-- The quotients of polynomials in the matrix entries by polynomials all of whose values are units
of `M`. -/
def rational : Subalgebra M (G → M) :=
  (polynomials M τ).saturation ((polynomials M τ).toSubmonoid ⊓ IsUnit.submonoid _) inf_le_left

variable (M) in
/-- The ring of the functions `G → M` that are rational in the entries of `τ`, with invertible
denominators (`rational`). For `M = ℂ` these are the rational functions on the Zariski closure of
`τ G` with a denominator that has no zero on `τ G`. -/
def RationalFunction : Type := rational M τ
deriving CommRing, Algebra M, Algebra ℂ, IsScalarTower ℂ M

instance : FaithfulSMul M (RationalFunction M τ) :=
  (faithfulSMul_iff_algebraMap_injective ..).2 fun _ _ eq ↦ congr(($eq).1 1)

/-- The Zariski closure of `τ G` is irreducible: its coordinate ring, the ring of the complex
polynomial functions on the group, is a domain. -/
class HasIrreducibleClosure : Prop extends IsDomain (polynomials ℂ τ)

variable {τ} {φ : G → M}

/-- A complex linear map, applied to the values, takes polynomials to polynomials. -/
theorem comp_mem_polynomials (T : M →ₗ[ℂ] M') (hφ : φ ∈ polynomials M τ) :
    T ∘ φ ∈ polynomials M' τ := by
  obtain ⟨P, rfl⟩ := hφ
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨.C (T a), funext (by simp)⟩
  | add P Q hP hQ => exact mem_of_eq_of_mem (funext (by simp)) (add_mem hP hQ)
  | mul_X P k hP =>
    -- The values of an entry are complex numbers, so `T` commutes with the multiplication by it.
    refine mem_of_eq_of_mem (funext fun γ ↦ ?_) (mul_mem ⟨.X k, rfl⟩ hP)
    simp [uncurry, mul_comm, ← Algebra.smul_def]

/-- A right translation of the group takes polynomials to polynomials. -/
theorem comp_mul_mem_polynomials (g : G) (hφ : φ ∈ polynomials M τ) :
    φ ∘ (· * g) ∈ polynomials M τ := by
  -- As `τ (γ g)⁻¹ = τ g⁻¹ τ γ⁻¹`, the translate of `P` arises by the substitution `T` for `τ g⁻¹`.
  obtain ⟨P, rfl⟩ := hφ
  obtain ⟨T, substitute⟩ := (Matrix.const M (τ g⁻¹)).exists_aeval_uncurry_mul
  have translate (γ) : polynomialFunction M τ (T P) γ = polynomialFunction M τ P (γ * g) := by
    simp [substitute]
  exact ⟨T P, funext translate⟩

/-- A homomorphism between rings of functions that preserves polynomials preserves their
quotients. -/
theorem map_mem_rational (Φ : (G → M) →+* G → M')
    (keeps : ∀ {φ}, φ ∈ polynomials M τ → Φ φ ∈ polynomials M' τ) (hφ : φ ∈ rational M τ) :
    Φ φ ∈ rational M' τ :=
  have ⟨d, hd, mem⟩ := hφ
  ⟨Φ d, ⟨keeps hd.1, hd.2.map Φ⟩, mem_of_eq_of_mem (map_mul Φ d φ).symm (keeps mem)⟩

/-- The group acts on rational functions by right translation. -/
instance : MulSemiringAction G (RationalFunction M τ) where
  smul g φ := ⟨φ.1 ∘ (· * g), map_mem_rational (.pi fun γ ↦ Pi.evalRingHom _ (γ * g))
    (comp_mul_mem_polynomials g) φ.2⟩
  one_smul φ := Subtype.ext (funext fun γ ↦ congrArg φ.1 (mul_one γ))
  mul_smul g h φ := Subtype.ext (funext fun γ ↦ congrArg φ.1 (mul_assoc γ g h).symm)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance : SMulCommClass G ℂ (RationalFunction M τ) := ⟨fun _ _ _ ↦ rfl⟩

variable (τ) in
/-- A homomorphism of complex algebras, applied to the values of rational functions. -/
def map (f : M →ₐ[ℂ] M') : RationalFunction M τ →ₐ[ℂ] RationalFunction M' τ :=
  ((f.compLeft G).comp ((rational M τ).val.restrictScalars ℂ)).codRestrict
    ((rational M' τ).restrictScalars ℂ) fun φ ↦
      map_mem_rational (f.compLeft G).toRingHom (comp_mem_polynomials f.toLinearMap) φ.2

variable (τ) in
/-- A derivation of `M`, applied to the values of rational functions. -/
def derivation (D : Derivation ℂ M M) :
    Derivation ℂ (RationalFunction M τ) (RationalFunction M τ) :=
  let D' : Derivation ℂ (G → M) (G → M) :=
    .mk' (D.toLinearMap.compLeft G) fun _ _ ↦ funext fun _ ↦ D.leibniz ..
  (D'.restrictSubalgebra ((rational M τ).restrictScalars ℂ)
    (D'.apply_mem_saturation inf_le_left fun _ ↦ comp_mem_polynomials D.toLinearMap) :)

/-- Some nonzero complex polynomial function vanishes at all zeros of a given nonzero rational
function. -/
theorem exists_polynomial_vanishing_on_zeros {φ : rational M τ} (ne : φ ≠ 0) :
    ∃ p : polynomials ℂ τ, p ≠ 0 ∧ ∀ γ, φ.1 γ = 0 → p.1 γ = 0 := by
  -- Apply to the numerator `d φ` a linear form `l` that is not zero at one of its values.
  obtain ⟨d, ⟨-, unit : IsUnit d⟩, mem⟩ := φ.2
  have numerator : d * φ ≠ 0 := by simpa [unit.mul_right_eq_zero]
  obtain ⟨γ, hγ⟩ := ne_iff.1 numerator
  obtain ⟨l, hl : l ((d * φ) γ) ≠ 0⟩ := Projective.exists_dual_ne_zero ℂ hγ
  exact ⟨⟨l ∘ (d * φ.1), comp_mem_polynomials l mem⟩, fun zero ↦ hl congr(($zero).1 γ),
    by simp +contextual⟩

/-- If the Zariski closure of `τ G` is irreducible and `M` is a domain, the rational functions form
a domain. -/
instance [HasIrreducibleClosure τ] [IsDomain M] : IsDomain (RationalFunction M τ) := by
  -- If the zeros of nonzero `φ` and `ψ` cover the group, so do those of two nonzero polynomials.
  have : NoZeroDivisors (rational M τ) := ⟨fun {φ ψ} zero ↦ by
    by_contra! ne
    obtain ⟨p, p_ne, p_zero⟩ := exists_polynomial_vanishing_on_zeros ne.1
    obtain ⟨q, q_ne, q_zero⟩ := exists_polynomial_vanishing_on_zeros ne.2
    refine mul_ne_zero p_ne q_ne (Subtype.ext (funext fun γ ↦ mul_eq_zero.2 ?_))
    exact (mul_eq_zero.1 congr(($zero).1 γ)).imp (p_zero γ) (q_zero γ)⟩
  exact NoZeroDivisors.to_isDomain (rational M τ)

/-- A rational function all of whose values are units is a unit. -/
instance : IsLocalHom (rational M τ).val where
  map_nonunit := by
    rintro ⟨φ, d, hd, mem⟩ ⟨u, rfl : _ = φ⟩
    have inverse : u⁻¹.1 ∈ rational M τ := ⟨d * u, ⟨mem, hd.2.mul u.isUnit⟩, by simpa using hd.1⟩
    exact .of_mul_eq_one ⟨_, inverse⟩ (Subtype.ext u.mul_inv)

/-- The evaluation of rational functions at `γ`, as a homomorphism of complex algebras. -/
def value (γ : G) : RationalFunction M τ →ₐ[ℂ] M := ((rational M τ).eval γ).restrictScalars ℂ

@[ext] theorem RationalFunction.ext {r s : RationalFunction M τ} (eq : ∀ γ, value γ r = value γ s) :
    r = s :=
  Subtype.ext (funext eq)

/-- The value of the translate `g • r` at `γ` is that of `r` at `γ g`. -/
theorem value_smul (γ g : G) (r : RationalFunction M τ) : value γ (g • r) = value (γ * g) r := rfl

/-- A matrix of rational functions is invertible if all its values are. -/
theorem isUnit_of_forall_value {X : Matrix n n (RationalFunction M τ)}
    (unit : ∀ γ, IsUnit (X.map (value γ))) : IsUnit X := by
  have determinant (γ) : IsUnit (value γ X.det) := by
    rw [AlgHom.map_det, ← isUnit_iff_isUnit_det]
    exact unit γ
  exact (isUnit_iff_isUnit_det _).2 (.of_map (rational M τ).val _ (Pi.isUnit_iff.2 determinant))

variable (M τ) in
/-- The matrix entries as rational functions: the coordinates of the generic point of the Zariski
closure of `τ G`. -/
def genericEntry (k : n × n) : RationalFunction M τ :=
  ⟨fun γ ↦ algebraMap ℂ M (τ γ⁻¹ k.1 k.2),
    Subalgebra.le_saturation ⟨.X k, funext fun _ ↦ MvPolynomial.aeval_X ..⟩⟩

theorem value_genericEntry (γ k) :
    value γ (genericEntry M τ k) = algebraMap ℂ M (τ γ⁻¹ k.1 k.2) := rfl

variable (M τ) in
/-- The developing matrix: the function `γ ↦ τ γ⁻¹`, as an invertible matrix of rational functions.
It is the generic point of the Zariski closure of `τ G`; for a monodromy representation it records
the monodromy on each translate of a curve in the covering space. -/
def developingMatrix : GL n (RationalFunction M τ) :=
  (isUnit_of_forall_value (X := of (genericEntry M τ).curry) fun γ ↦
    ((Group.isUnit γ⁻¹).map τ).map (Matrix.const M)).unit

variable (M τ) in
/-- Let the Zariski closure of `τ G` be irreducible and `M` a domain. The ring of rational functions
`G → M` has, over any subring `S` that contains `M`, a transcendence basis that consists of some of
the entries of the matrix `τ γ⁻¹` (`genericEntry`). -/
theorem exists_isTranscendenceBasis_genericEntry [HasIrreducibleClosure τ] [IsDomain M] (S : Type)
    [CommRing S] [Algebra M S] [Algebra S (RationalFunction M τ)]
    [IsScalarTower M S (RationalFunction M τ)] [FaithfulSMul S (RationalFunction M τ)] :
    ∃ E : Set (n × n), IsTranscendenceBasis S fun k : E ↦ genericEntry M τ k := by
  -- It is enough that each `φ` is algebraic over the ring `B` generated by `S` and the entries,
  -- which holds the polynomials.
  let B := Algebra.adjoin S (range (genericEntry M τ))
  have polynomial {ψ : RationalFunction M τ} (hψ : ψ.1 ∈ polynomials M τ) :
      ψ ∈ B.restrictScalars M := by
    obtain ⟨P, eq⟩ := hψ
    obtain rfl : P.aeval (genericEntry M τ) = ψ :=
      RationalFunction.ext fun γ ↦
        (P.comp_aeval_apply _ ((rational M τ).eval γ)).trans congr($eq γ)
    exact MvPolynomial.eval₂_mem (fun _ _ ↦ algebraMap_mem _ _)
      fun k ↦ Algebra.subset_adjoin ⟨k, rfl⟩
  have : Algebra.IsAlgebraic B (RationalFunction M τ) := ⟨fun φ ↦ by
    -- The denominator `d`, a unit, and the product `d φ` are polynomials.
    obtain ⟨d, ⟨hd, values⟩, product⟩ := φ.2
    let d' : RationalFunction M τ := ⟨d, Subalgebra.le_saturation hd⟩
    have unit : IsUnit d' := .of_map (rational M τ).val _ values
    exact .of_mul unit.mem_nonZeroDivisors (.of_mem (polynomial hd)) (.of_mem (polynomial product))⟩
  exact exists_isTranscendenceBasis_restrict S _

/-- Algebraic independence of some entries over a ring `B` of rational functions, written out: the
monomials in them, which are complex functions on the group, have no linear relation over `B`. -/
theorem algebraicIndependent_iff {B : Type} [CommRing B] [Algebra B (RationalFunction M τ)]
    {k : ι → n × n} :
    AlgebraicIndependent B (genericEntry M τ ∘ k) ↔ ∀ (s : Finset (ι →₀ ℕ)) (b : _ → B),
      (∀ γ, ∑ m ∈ s, (m.prod fun i e ↦ τ γ⁻¹ (k i).1 (k i).2 ^ e) •
        value γ (algebraMap B (RationalFunction M τ) (b m)) = 0) → ∀ m ∈ s, b m = 0 := by
  simp [algebraicIndependent_iff_linearIndependent_monomials, linearIndependent_iff',
    RationalFunction.ext_iff, Algebra.smul_def, map_finsuppProd, value_genericEntry, mul_comm]

/-- Entries that are algebraically independent over one nonzero complex algebra are so over all. -/
theorem algebraicIndependent_of_nontrivial [Nontrivial M] {k : ι → n × n}
    (free : AlgebraicIndependent M (genericEntry M τ ∘ k)) :
    AlgebraicIndependent M' (genericEntry M' τ ∘ k) := by
  -- Apply a linear form `l` to the coefficients `b` of a relation.
  rw [algebraicIndependent_iff] at free ⊢
  refine fun s b relation m hm ↦ (forall_dual_apply_eq_zero_iff ℂ _).1 fun l ↦ ?_
  let T := Algebra.linearMap ℂ M ∘ₗ l
  have zero : T (b m) = 0 := free s (T ∘ b) (fun γ ↦ by simpa using! congrArg T (relation γ)) m hm
  simpa [T] using zero

open MvPolynomial in
/-- Let `τ` be a representation of a subgroup `G` of finite index. The image of some smaller
subgroup of finite index has an irreducible Zariski closure. -/
theorem exists_finiteIndex_hasIrreducibleClosure {D : Type} [Group D] {G : Subgroup D}
    [G.FiniteIndex] (τ : G →* Matrix n n ℂ) : ∃ (H : Subgroup D) (le : H ≤ G),
      H.FiniteIndex ∧ HasIrreducibleClosure (τ.comp (Subgroup.inclusion le)) := by
  -- Give `G` the Zariski topology, which `τ` induces from the spectrum of the polynomial ring. It
  -- is noetherian.
  let point (γ : G) := pointToPoint (k := ℂ) (uncurry (τ γ))
  let : TopologicalSpace G := .induced point inferInstance
  have inducing := Topology.IsInducing.induced point
  have := inducing.noetherianSpace
  -- A translation is continuous, as it acts on the matrix entries by a linear substitution `T`.
  have : ContinuousConstSMul G G := ⟨fun g ↦ inducing.continuous_iff.2 <| by
    obtain ⟨T, value⟩ := (τ g).exists_aeval_uncurry_mul
    have translate (γ) : (point γ).comap T.toRingHom = point (g * γ) := by
      ext P
      simp [point, pointToPoint, value, -aeval_eq_eval]
    exact ((PrimeSpectrum.continuous_comap _).comp inducing.continuous).congr translate⟩
  -- Regard the identity component `H` as a subgroup of `D`, with the representation `τ'`.
  obtain ⟨H, _, irreducible⟩ := exists_finiteIndex_isIrreducible G
  have index : (H.map G.subtype).index ≠ 0 := by
    simp [Subgroup.index_map_subtype, Subgroup.FiniteIndex.index_ne_zero]
  have le := Subgroup.map_subtype_le H
  let τ' := τ.comp (Subgroup.inclusion le)
  -- A polynomial gives the zero function on `H` if and only if it vanishes on the image of `H` in
  -- the spectrum; inversion permutes `H`.
  have ker_eq :
      RingHom.ker (polynomialFunction ℂ τ') = PrimeSpectrum.vanishingIdeal (point '' H) := by
    ext P
    rw [RingHom.mem_ker, _root_.funext_iff, inv_surjective.forall,
      PrimeSpectrum.mem_vanishingIdeal, forall_mem_image]
    simp [point, pointToPoint, τ']
    rfl
  -- This image is irreducible. So the ideal is prime, and the quotient by it is a domain.
  have : (RingHom.ker (polynomialFunction ℂ τ')).IsPrime := by
    rw [ker_eq, ← PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime]
    exact irreducible.image point inducing.continuous.continuousOn
  exact ⟨_, le, ⟨index⟩,
    { toIsDomain := (Ideal.quotientKerEquivRange _).symm.toMulEquiv.isDomain _ }⟩

end Monodromy
