import Lib.AxSchanuel.Orbit
import Lib.Valuation.Place.Chevalley

/-!
# The differential algebra of the Ax–Schanuel theorem

This file constructs the Lie algebra of Ax–Schanuel. Take a Zariski dense patch (a holomorphic image
of a domain) in a covering space of an algebraic base, with covering group `G` (`DensePatch`) and a
monodromy representation `τ` whose image has an irreducible Zariski closure
(`HasIrreducibleClosure`). On the translates of the patch let the *developing matrix* `c` be
the constant `(τ γ)⁻¹` on the translate by `γ⁻¹`; it imitates a fundamental solution of a linear
differential equation. With the functions on the patch, its entries generate a field `L`, which
contains a ring of functions on the covering space (`Monodromy.translates`). By Ax's
lemma, as `D` runs through the derivations of `L` that lift vector fields on the base, the `c⁻¹ D c`
are spanned by a Lie algebra `𝔥` of constant matrices: the infinitesimal monodromy.

The main result compares `𝔥` with the group: a space of matrices is normalised by `τ G` if and only
if it is normalised by `𝔥` (`forall_conj_mem_iff_forall_lie_mem`). The file is read by
`Lib.AxSchanuel.Count` and `Lib.AxSchanuel.Main`.

Reference: Blázquez-Sanz, Casale, Freitag and Nagloo, *A differential approach to Ax–Schanuel I*,
2021, Thm 3.6 and Lemmas 3.9, 3.10; Ax, *On Schanuel's conjectures*, 1971.
-/

open Matrix Module Set

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

noncomputable section

/-- **Descent** for spaces of matrices. Let the `T a` be additive operators on a field `L`, such as
automorphisms and derivations, and suppose that every `f` with `T a f = T a 1 * f` for all `a` lies
in `K`. Then an `L`-space of matrices that is stable under the `T a`, applied to the entries, is
spanned by its matrices over `K`. -/
theorem Matrix.le_spanOver_of_forall_map_mem {K L n α : Type} [Field K] [Field L] [Algebra K L]
    [Fintype n] (T : α → L →+ L)
      (constants : ∀ f, (∀ a, T a f = T a 1 * f) → f ∈ range (algebraMap K L))
    {V : Submodule L (Matrix n n L)} (stable : ∀ a, ∀ X ∈ V, X.map (T a) ∈ V) :
    V ≤ spanOver K L {a | a.map (algebraMap K L) ∈ V} := by
  -- View the matrices as vectors through `e`, and descend there.
  let e := (LinearEquiv.curry L L n n).trans (ofLinearEquiv L)
  let W := spanOver K L {a | a.map (algebraMap K L) ∈ V}
  have le : V.comap e.toLinearMap ≤ W.comap e.toLinearMap :=
    Submodule.le_of_stable_of_forall_algebraMap_comp_mem T constants
      (stable := fun a v => stable a (e v))
      (rational := fun c hc => Submodule.subset_span ⟨of c.curry, hc, rfl⟩)
  exact (Submodule.comap_le_comap_iff_of_surjective e.surjective).1 le

/-- Let Taylor's theorem hold at `x` for the derivations `δ i` of `A`, and let `A` be embedded in a
field `L`. A member of `L` that is algebraic over `A` is a complex constant if an extension of each
`δ i` annihilates it. -/
theorem Derivation.IsTaylorPoint.mem_range_of_isAlgebraic {A L ι : Type} [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Field L] [Algebra ℂ L] [Algebra A L] [IsScalarTower ℂ A L] [FaithfulSMul A L]
    {δ : ι → Derivation ℂ A A} {x} (hδ : IsTaylorPoint δ x) {f : L} (algebraic : IsAlgebraic A f)
    (kills : ∀ i, ∃ D : Derivation ℂ L L,
      (∀ a, D (algebraMap A L a) = algebraMap A L (δ i a)) ∧ D f = 0) :
    f ∈ range (algebraMap ℂ L) := by
  -- Extend the point `x` to a place `π` of `L`. Then `f` or `f⁻¹` is finite there, say `f`.
  choose D extension zero using kills
  obtain ⟨V, ψ, π, -, embeds, values⟩ :=
    (algebraMap A L).exists_valuationSubring_comp_eq x.toRingHom (by simp +contextual)
  replace embeds (a) : ψ a = algebraMap A L a := congr($embeds a)
  replace values (a) : π (ψ a) = x a := congr($values a)
  wlog finite : f ∈ V generalizing f
  · obtain ⟨c, eq⟩ := this algebraic.inv (by simp [leibniz_inv, zero])
      ((V.mem_or_inv_mem f).resolve_left finite)
    exact ⟨c⁻¹, by simp [eq]⟩
  -- Subtract the value `c` of `f`. The difference `g` is a constant that vanishes at the place.
  let c := π ⟨f, finite⟩
  let g : V := ⟨f, finite⟩ - ψ (algebraMap ℂ A c)
  have g_eq : g = f - algebraMap ℂ L c := by simp [g, embeds, ← IsScalarTower.algebraMap_apply]
  have vanishes : π g = 0 := by simp [g, c, values]
  have constant (i) : D i g = 0 := by simp [g_eq, zero]
  -- If `g ≠ 0`, it has an equation `P` over `A` whose constant term is not zero.
  refine ⟨c, by_contra fun ne => ?_⟩
  have g_algebraic : IsAlgebraic A g.1 := algebraic.sub (embeds _ ▸ isAlgebraic_algebraMap _)
  obtain ⟨P, P_ne, root⟩ := g_algebraic.exists_coeff_ne_zero_and_aeval_eq_zero
    (by simp [g_eq, sub_eq_zero, Ne.symm ne])
  -- But Taylor's theorem applies to the constant terms of the relations `∑ b j * g ^ j = 0` among
  -- the same powers of `g`.
  let s := Finset.range (P.natDegree + 1)
  let relations := {b : ℕ → A | ∑ j ∈ s, ψ (b j) * g ^ j = 0}
  have mem : ⇑P.coeff ∈ relations := Subtype.ext <| by
    simpa [s, embeds, Polynomial.aeval_eq_sum_range, Algebra.smul_def] using root
  refine P_ne (hδ ((· 0) '' relations) ?_ _ ⟨_, mem, rfl⟩)
  rintro _ ⟨b, hb, rfl⟩
  -- As `g` vanishes at the place, the value of a relation there is that of its constant term.
  have value : x (b 0) = 0 := by
    simpa [s, values, vanishes, Finset.sum_range_succ'] using congrArg π hb.out
  -- As `g` is a constant, the derivative of a relation is a relation.
  have derived (i) : δ i ∘ b ∈ relations := Subtype.ext <| by
    simpa [embeds, extension, constant, mul_comm] using congr(D i ($(hb.out)).1)
  exact ⟨value, fun i => ⟨_, derived i, rfl⟩⟩

/-- Let Taylor's theorem hold for the derivations `δ i` of a domain `A`, and let `π` embed `A` in a
field `L`. A member of `L` is a complex constant if it is annihilated by all derivations that act
on `A` as linear combinations of the `δ i` (`lifts`). -/
theorem Derivation.IsTaylorPoint.mem_range_algebraMap {A L σ : Type} [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Field L] [Algebra ℂ L] [Fintype σ] {δ : σ → Derivation ℂ A A} {x}
    (hδ : IsTaylorPoint δ x) {π : A →ₐ[ℂ] L} (injective : Function.Injective π) {f : L}
    (kills : ∀ D ∈ lifts δ π, D f = 0) : f ∈ range (algebraMap ℂ L) := by
  -- The member is algebraic over `A`, as the derivations over `A` annihilate it.
  classical
  let := π.toAlgebra
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective ..).2 injective
  have := Algebra.charZero_of_charZero ℂ A
  have algebraic : IsAlgebraic A f := isAlgebraic_of_forall_apply_eq_zero fun D =>
    kills (D.restrictScalars ℂ) ⟨0, fun a => (D.map_algebraMap a).trans (by simp)⟩
  -- The extensions of the `δ i` to `L` annihilate it too.
  refine hδ.mem_range_of_isAlgebraic algebraic fun i => ?_
  obtain ⟨D, eq⟩ := (δ i).exists_extension_algHom π injective
  exact ⟨D, eq, kills D ⟨Pi.single i 1, by simpa [Pi.single_apply] using! eq⟩⟩

/-! ### The logarithmic derivative of an invertible matrix -/

namespace Matrix

variable {L n : Type} [CommRing L] [Algebra ℂ L] [Fintype n] [DecidableEq n]
  {D D' : Derivation ℂ L L}

theorem const_map (a : Matrix n n ℂ) : (const L a).map D = 0 :=
  Matrix.ext fun _ _ => D.map_algebraMap _

theorem const_lie (a b : Matrix n n ℂ) : const L ⁅a, b⁆ = ⁅const L a, const L b⁆ :=
  ((const L).toLieHom.map_lie a b :)

omit [DecidableEq n] in
/-- The span over `L` of a space of complex matrices is stable under every derivation, applied to
the entries. -/
theorem map_mem_spanOver {W : Submodule ℂ (Matrix n n ℂ)} {X : Matrix n n L}
    (hX : X ∈ spanOver ℂ L W) : X.map D ∈ spanOver ℂ L W :=
  mem_spanOver_iff.2 fun φ => mem_spanOver_iff.1 hX (φ ∘ₗ D)

namespace GeneralLinearGroup

variable (c : GL n L)

/-- The logarithmic derivative `c⁻¹ D c` of an invertible matrix along a derivation `D`. It is the
Maurer–Cartan form evaluated at `D`. -/
def logDerivative : Derivation ℂ L L →ₗ[L] Matrix n n L :=
  .mulLeft _ c⁻¹.1 ∘ₗ { toFun D := c.1.map D, map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- Conjugation `X ↦ c X c⁻¹`. -/
def conj : Module.End L (Matrix n n L) := .mulLeftRight _ (c.1, c⁻¹.1)

variable {c}

/-- The logarithmic derivative along `D` is `X` if and only if `D c = c X`. -/
theorem logDerivative_eq_iff {X} : c.logDerivative D = X ↔ c.1.map D = c.1 * X :=
  Units.inv_mul_eq_iff_eq_mul _

theorem map_eq_mul_logDerivative : c.1.map D = c.1 * c.logDerivative D :=
  logDerivative_eq_iff.1 rfl

/-- The Maurer–Cartan equation: the logarithmic derivative `ω` satisfies
`ω ⁅D, D'⁆ = D (ω D') - D' (ω D) + ⁅ω D, ω D'⁆`. -/
theorem logDerivative_lie : c.logDerivative ⁅D, D'⁆ = (c.logDerivative D').map D -
    (c.logDerivative D).map D' + ⁅c.logDerivative D, c.logDerivative D'⁆ := by
  rw [logDerivative_eq_iff]
  show (c.1.map D').map D - (c.1.map D).map D' = _
  simp only [map_eq_mul_logDerivative, Derivation.matrix_map_mul, Ring.lie_def]
  noncomm_ring

/-- The derivative of a conjugate: `D (c X c⁻¹) = c (⁅c⁻¹ D c, X⁆ + D X) c⁻¹`. -/
theorem conj_map (X : Matrix n n L) :
    (c.conj X).map D = c.conj (⁅c.logDerivative D, X⁆ + X.map D) := by
  -- Differentiate the identity `(c X c⁻¹) c = c X`, where `D c = c ω`.
  set ω := c.logDerivative D
  have product (X) : c.conj X * c.1 = c.1 * X := Units.inv_mul_cancel_right ..
  have derivative : (c.conj X).map D * c.1 + c.1 * X * ω = c.1 * ω * X + c.1 * X.map D := by
    have leibniz := congr(($(product X)).map D)
    rwa [D.matrix_map_mul, D.matrix_map_mul, map_eq_mul_logDerivative, ← mul_assoc,
      product] at leibniz
  rw [← c.mul_left_inj, product, Ring.lie_def]
  linear_combination (norm := noncomm_ring) derivative

end GeneralLinearGroup

end Matrix

open Matrix.GeneralLinearGroup Monodromy

variable {G A M σ n : Type} [Group G] [CommRing A] [IsDomain A] [Algebra ℂ A]
  [MulSemiringAction G A] [SMulCommClass G ℂ A] [CommRing M] [IsDomain M] [Algebra ℂ M] [Fintype σ]
  [Fintype n] [DecidableEq n] {τ : G →* Matrix n n ℂ} [HasIrreducibleClosure τ]
  {𝒞 : DensePatch G A M σ}

/-! ### The developing matrix -/

namespace Monodromy

variable (M τ) in
/-- The field generated by the ring `M` of functions on the patch and the entries of the monodromy
matrix. A function `G → M` is read as a function on the union of the translates of the patch, one
for each `γ ∈ G`; the members of the field are quotients of such functions. -/
abbrev OrbitField : Type := FractionRing (RationalFunction M τ)

/-- Let `f` be a quotient of rational functions `G → M` (`OrbitField`) that is invariant under the
right translations of `G`. Then `f` is algebraic over the ring `M` of constant functions. -/
theorem isAlgebraic_of_invariant {f : OrbitField M τ} (invariant : ∀ g : G, g • f = f) :
    IsAlgebraic M f := by
  -- We show that `f` is a quotient `x / y` of two constant functions. Write `f = a / b`, and take
  -- the values `x` and `y` on a translate where `b ≠ 0`.
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (RationalFunction M τ) f
  rw [mem_nonZeroDivisors_iff_ne_zero] at hb
  obtain ⟨γ, ne : value γ b ≠ 0⟩ := not_forall.1 (mt RationalFunction.ext hb)
  -- By invariance `a y = x b` on all translates.
  have cross : a * algebraMap M _ (value γ b) = algebraMap M _ (value γ a) * b :=
    RationalFunction.ext <| (mul_left_surjective γ).forall.2 fun g =>
      congr(value γ $((FractionRing.smul_div_eq_iff hb).1 (invariant g)))
  have quotient : algebraMap _ (OrbitField M τ) a / algebraMap _ _ b =
      algebraMap M _ (value γ a) * (algebraMap M _ (value γ b))⁻¹ := by
    simpa [← IsScalarTower.algebraMap_apply, hb, ne, field, mul_comm] using
      congr(algebraMap _ (OrbitField M τ) $cross)
  exact quotient ▸ (isAlgebraic_algebraMap _).mul (isAlgebraic_algebraMap _).inv

variable (M τ) in
/-- The developing matrix `c` (`Monodromy.developingMatrix`) as a matrix over the field
`OrbitField`. It is the generic point of the Zariski closure of `τ G`. -/
def development : GL n (OrbitField M τ) := (developingMatrix M τ).map (algebraMap ..)

/-- The developing matrix `c` is equivariant: its translate by `g` is `(τ g)⁻¹ c`. -/
theorem development_map_smul (g : G) :
    g • (development M τ).1 = const _ (τ g⁻¹) * (development M τ).1 := by
  -- For rational functions this is the identity `τ (γ g)⁻¹ = τ g⁻¹ τ γ⁻¹`.
  ext i j
  have translate : g • genericEntry M τ (i, j) = ∑ l, τ g⁻¹ i l • genericEntry M τ (l, j) :=
    RationalFunction.ext fun γ => by
      simp [value_smul, value_genericEntry, Matrix.mul_apply, Algebra.smul_def]
  -- Its image in the field is the entry `(i, j)` of the claim.
  simpa [algebraMap.smul', Matrix.mul_apply, Algebra.smul_def] using!
    congrArg (algebraMap _ (OrbitField M τ)) translate

omit [HasIrreducibleClosure τ] in
/-- Let `a` be a complex matrix, `W` a space of complex matrices and `c` the developing matrix
(`development`). Then `c a c⁻¹` lies in the span of `W` over the field of functions if and only if
all conjugates of `a` by `τ G` lie in `W`. -/
theorem development_conj_mem_iff {W : Submodule ℂ (Matrix n n ℂ)} {a} :
    (development M τ).conj (const _ a) ∈ spanOver ℂ _ W ↔ ∀ γ, τ γ * a * τ γ⁻¹ ∈ W := by
  -- The entries of `X = c a c⁻¹` are rational functions. Such a function is zero if it is zero in
  -- the field of fractions, or at all `γ`. So membership in the span can be tested in either way.
  let c := developingMatrix M τ
  let X := c.conj (const _ a)
  have map_eq {S : Type} [CommRing S] [Algebra ℂ S] (f : _ →ₐ[ℂ] S) :
      X.map f = (c.map f.toRingHom).conj (const S a) := by
    simp only [X, conj, LinearMap.mulLeftRight_apply, Matrix.map_mul, AlgHom.mapMatrix_apply,
      map_map, Function.comp_def, Algebra.ofId_apply, f.commutes]
    rfl
  have values (γ) : c.map (value γ).toRingHom = .map (algebraMap ℂ M) (τ.toHomUnits γ⁻¹) :=
    Units.ext rfl
  let π := IsScalarTower.toAlgHom ℂ (RationalFunction M τ) (OrbitField M τ)
  have generic : c.map π.toRingHom = development M τ := rfl
  calc _ ↔ X ∈ spanOver ℂ (RationalFunction M τ) W := by
        rw [mem_spanOver_iff_forall_map_mem X (fun _ : Unit => π) (by simp [π])]
        simp only [map_eq, generic, forall_const]
    _ ↔ ∀ γ, (conj (τ.toHomUnits γ⁻¹) a).map (algebraMap ℂ M) ∈ spanOver ℂ M W := by
        rw [mem_spanOver_iff_forall_map_mem X value (by simp [RationalFunction.ext_iff])]
        simp only [map_eq, values, conj, LinearMap.mulLeftRight_apply, Matrix.map_mul]
        rfl
    _ ↔ ∀ γ, conj (τ.toHomUnits γ⁻¹) a ∈ W := by simp only [map_algebraMap_mem_spanOver_iff]
    _ ↔ _ := by
        rw [inv_surjective.forall]
        simp [conj, ← map_inv]

end Monodromy

namespace DensePatch

/-! ### Vector fields -/

variable (𝒞 τ) in
/-- The vector fields: the derivations `D` of the field of functions on the translates of the patch
that lift a vector field `∑ c_i ∂ / ∂ξ_i` on the base. That is, `D a = ∑ c_i ∂a / ∂ξ_i` after
restriction to these translates (`restrictOrbit`), for all `a` in the ring `translates` of
functions on the covering space. -/
abbrev vectorFields : Submodule (OrbitField M τ) (Derivation ℂ (OrbitField M τ) (OrbitField M τ)) :=
  Derivation.lifts (𝒞.rationalDeriv τ) ((IsScalarTower.toAlgHom ..).comp (𝒞.restrictOrbit τ))

variable {D D' : Derivation ℂ (OrbitField M τ) (OrbitField M τ)} {f : OrbitField M τ}

omit [IsDomain M] [HasIrreducibleClosure τ] in
/-- The bracket of two vector fields is a vector field. -/
theorem lie_mem_vectorFields (hD : D ∈ 𝒞.vectorFields τ) (hD' : D' ∈ 𝒞.vectorFields τ) :
    ⁅D, D'⁆ ∈ 𝒞.vectorFields τ :=
  Derivation.lie_mem_lifts (fun i j _ => value_one_injective (𝒞.partialDeriv_comm i j _)) hD hD'

/-- The translate `g D g⁻¹` of a vector field `D` by `g ∈ G` is a vector field. -/
theorem exists_translate_mem_vectorFields (hD : D ∈ 𝒞.vectorFields τ) (g : G) :
    ∃ D' ∈ 𝒞.vectorFields τ, ∀ f, D' (g • f) = g • D f := by
  obtain ⟨c, hc⟩ := hD
  obtain ⟨D', eq : ∀ f, D' (g • f) = g • D f⟩ :=
    D.exists_extension_algHom (MulSemiringAction.toAlgHom ℂ _ g) (MulAction.injective g)
  -- Translate the identity for `a`. It becomes the identity for `g a`.
  refine ⟨D', ⟨g • c, (MulAction.surjective g).forall.2 fun a => ?_⟩, eq⟩
  let π := (IsScalarTower.toAlgHom ℂ _ (OrbitField M τ)).comp (𝒞.restrictOrbit τ)
  have equivariant (b) : π (g • b) = g • π b := algebraMap.smul' g (𝒞.restrictOrbit τ b) _
  calc D' (π (g • a)) = g • D (π a) := by rw [equivariant, eq]
    _ = ∑ i, g • c i * g • π (𝒞.rationalDeriv τ i a) := by
      simp only [π, hc, Finset.smul_sum, smul_mul']
    _ = ∑ i, g • c i * π (g • 𝒞.rationalDeriv τ i a) := by simp only [equivariant]

/-- A function that is annihilated by all vector fields is a complex constant. -/
theorem mem_range_of_forall_vectorFields (kills : ∀ D ∈ 𝒞.vectorFields τ, D f = 0) :
    f ∈ range (algebraMap ℂ _) := by
  -- The orbit is dense, so the functions with rational translates embed in the field.
  have taylor : Derivation.IsTaylorPoint (𝒞.rationalDeriv τ) _ :=
    𝒞.taylor.comp value_one_injective fun _ _ => rfl
  exact taylor.mem_range_algebraMap
    ((IsFractionRing.injective ..).comp 𝒞.restrictOrbit_injective) kills

/-! ### Ax's lemma -/

variable (τ) in
/-- Let the derivation `δ` of the ring `M` of functions on the patch lift a vector field on the base
(`Derivation.lifts`), as a derivative along the patch does. Applied to functions `G → M` value by
value, it extends to a member of `vectorFields` that annihilates the developing matrix
`γ ↦ τ γ⁻¹`. -/
theorem exists_extension_mem_vectorFields (δ : Derivation.lifts 𝒞.partialDeriv 𝒞.ev) :
    ∃ D ∈ 𝒞.vectorFields τ, (development M τ).logDerivative D = 0 ∧
      ∀ m, D (algebraMap M _ m) = algebraMap M _ (δ.1 m) := by
  -- On each translate `δ` obeys the chain rule, with coefficients `c`, and the developing matrix
  -- is constant.
  obtain ⟨δ, c, hc⟩ := δ
  have chain (a) : derivation τ δ (𝒞.restrictOrbit τ a) =
      ∑ i, algebraMap M _ (c i) * 𝒞.restrictOrbit τ (𝒞.rationalDeriv τ i a) := by
    ext γ
    rw [map_sum]
    exact hc (value γ a.1)
  have constant (k) : derivation τ δ (genericEntry M τ k) = 0 :=
    RationalFunction.ext fun γ => δ.map_algebraMap _
  -- Both facts pass to the extension `D`.
  obtain ⟨D, eq : ∀ r, D (algebraMap _ _ r) = algebraMap _ _ (derivation τ δ r)⟩ :=
    (derivation τ δ).exists_extension_algHom (IsScalarTower.toAlgHom ℂ _ (OrbitField M τ))
      (IsFractionRing.injective ..)
  have field : D ∈ 𝒞.vectorFields τ := ⟨fun i => algebraMap M _ (c i), fun a => by
    simp [eq, chain, ← IsScalarTower.algebraMap_apply]⟩
  have fixes : (development M τ).1.map D = 0 :=
    Matrix.ext fun i l => (eq (genericEntry M τ (i, l))).trans (by simp [constant])
  exact ⟨D, field, logDerivative_eq_iff.2 (by simp [fixes]), fun m => eq (algebraMap M _ m)⟩

/-- **Ax's lemma.** Let a function on the orbit be algebraic over the functions on the patch, as an
invariant function is (`isAlgebraic_of_invariant`). It is a complex constant if it is annihilated by
every vector field that annihilates the developing matrix. -/
theorem mem_range_of_isAlgebraic (algebraic : IsAlgebraic M f)
    (kills : ∀ D ∈ 𝒞.vectorFields τ, (development M τ).logDerivative D = 0 → D f = 0) :
    f ∈ range (algebraMap ℂ _) := by
  -- The derivatives along the patch extend to such vector fields, so they annihilate it.
  refine 𝒞.taylor_ev.mem_range_of_isAlgebraic algebraic fun δ => ?_
  obtain ⟨D, field, fixes, extension⟩ := exists_extension_mem_vectorFields τ δ
  exact ⟨D, extension, kills D field fixes⟩

/-! ### The Lie algebra -/

variable (𝒞 τ) in
/-- The Lie algebra `𝔥` of the constant matrices that are logarithmic derivatives `c⁻¹ D c` along
vector fields `D`. It plays the part of the Lie algebra of the algebraic monodromy group. -/
def lieAlgebra : LieSubalgebra ℂ (Matrix n n ℂ) where
  toSubmodule := (((𝒞.vectorFields τ).map (development M τ).logDerivative).restrictScalars ℂ).comap
    (const _).toLinearMap
  lie_mem' := by
    rintro a b ⟨D, hD, a_eq : _ = const _ a⟩ ⟨D', hD', b_eq : _ = const _ b⟩
    refine ⟨_, lie_mem_vectorFields hD hD', ?_⟩
    rw [logDerivative_lie, a_eq, b_eq, const_map, const_map, sub_zero, zero_add]
    exact (const_lie a b).symm

/-- The logarithmic derivative along any vector field is a linear combination of elements of `𝔥`,
with functions as coefficients. -/
theorem logDerivative_mem_span_lieAlgebra (hD : D ∈ 𝒞.vectorFields τ) :
    (development M τ).logDerivative D ∈ spanOver ℂ _ (𝒞.lieAlgebra τ) := by
  -- The space `V` of logarithmic derivatives `ω D` along vector fields is stable under the group.
  let ω := (development M τ).logDerivative
  let V := (𝒞.vectorFields τ).map ω
  have translate (g : G) : ∀ X ∈ V, g • X ∈ V := by
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨D', hD', eq⟩ := exists_translate_mem_vectorFields hD g
    let c := (development M τ).1
    refine ⟨D', hD', logDerivative_eq_iff.2 ?_⟩
    calc c.map D' = g • (g⁻¹ • c).map D := Matrix.ext fun _ _ => by simp [← eq]
      _ = g • (g⁻¹ • c * ω D) := by
        rw [development_map_smul, D.matrix_map_mul, const_map, zero_mul, zero_add,
          map_eq_mul_logDerivative, mul_assoc]
      _ = c * _ := Matrix.ext fun _ _ => by simp [Matrix.mul_apply, Finset.smul_sum]
  -- By the Maurer–Cartan equation it is stable under the vector fields with `D c = 0`.
  let Fixing := 𝒞.vectorFields τ ⊓ ω.ker
  have differentiate (D₀ : Fixing) : ∀ X ∈ V, X.map D₀.1 ∈ V := by
    rintro _ ⟨D, hD, rfl⟩
    have zero : ω D₀ = 0 := D₀.2.2
    have eq : ω ⁅D₀.1, D⁆ = (ω D).map D₀.1 := by simp [ω, logDerivative_lie, zero]
    exact ⟨_, lie_mem_vectorFields D₀.2.1 hD, eq⟩
  -- By Ax's lemma the common constants of both kinds of operators are the complex numbers.
  let T : G ⊕ Fixing → OrbitField M τ →+ _ := Sum.elim (DistribSMul.toAddMonoidHom _) fun D => D.1
  have constants (f) (fixed : ∀ a, T a f = T a 1 * f) : f ∈ range (algebraMap ℂ _) :=
    mem_range_of_isAlgebraic (isAlgebraic_of_invariant fun g => by simpa [T] using fixed (.inl g))
      fun D hD zero => by simpa [T] using fixed (.inr ⟨D, hD, zero⟩)
  exact le_spanOver_of_forall_map_mem T constants (V := V)
    (Sum.rec translate differentiate) ⟨D, hD, rfl⟩

/-- **The group and the Lie algebra `𝔥` have the same invariant subspaces.** A space `W` of complex
matrices is stable under conjugation by `τ G`, whose Zariski closure is assumed irreducible, if and
only if it is stable under brackets with `𝔥`. -/
theorem forall_conj_mem_iff_forall_lie_mem (W : Submodule ℂ (Matrix n n ℂ)) :
    (∀ γ, ∀ b ∈ W, τ γ * b * τ γ⁻¹ ∈ W) ↔ ∀ a ∈ 𝒞.lieAlgebra τ, ∀ b ∈ W, ⁅a, b⁆ ∈ W := by
  refine ⟨fun stable a ⟨D, _, (eq : _ = const _ a)⟩ b hb => ?_, fun stable γ b hb => ?_⟩
  · -- Apply to `c b c⁻¹` a vector field with logarithmic derivative `a`, and restrict to the patch.
    have derivative :
        ((development M τ).conj (const _ b)).map D = (development M τ).conj (const _ ⁅a, b⁆) := by
      rw [conj_map, eq, const_map, add_zero, const_lie]
    have values : ∀ γ, τ γ * ⁅a, b⁆ * τ γ⁻¹ ∈ W := by
      rw [← development_conj_mem_iff (M := M), ← derivative]
      exact map_mem_spanOver (development_conj_mem_iff.2 (stable · b hb))
    simpa using values 1
  -- Conversely, let `S` be the span of `W` over `L`. The space `V = c S c⁻¹` is stable under all
  -- vector fields.
  let L := OrbitField M τ
  let S : Submodule L (Matrix n n L) := spanOver ℂ L W
  let V := S.map (development M τ).conj
  have V_stable (D : 𝒞.vectorFields τ) : ∀ X ∈ V, X.map D.1 ∈ V := by
    rintro _ ⟨X, hX, rfl⟩
    -- The bracket is bilinear, so it is enough that `⁅𝔥, W⁆` lies in `W`.
    have bracket : ⁅(development M τ).logDerivative D, X⁆ ∈ S := by
      refine LinearMap.BilinMap.apply_apply_mem_of_mem_span S _ _ (LieAlgebra.ad L _).toLinearMap
        ?_ _ _ (logDerivative_mem_span_lieAlgebra D.2) hX
      rintro _ ⟨a, ha, rfl⟩ _ ⟨w, hw, rfl⟩
      exact Submodule.subset_span ⟨_, stable a ha w hw, const_lie a w⟩
    exact ⟨_, add_mem bracket (map_mem_spanOver hX), (conj_map X).symm⟩
  -- So it is spanned by a space `U` of constant matrices. This contains `W`, since `c = 1` on the
  -- patch.
  let U := (V.restrictScalars ℂ).comap (const L).toLinearMap
  have constant : V ≤ spanOver ℂ L U :=
    le_spanOver_of_forall_map_mem (fun D : 𝒞.vectorFields τ => D.1)
      (fun f kills => mem_range_of_forall_vectorFields (by simpa using kills)) V_stable
  have mem {w} (hw : w ∈ W) : (development M τ).conj (const L w) ∈ V :=
    ⟨_, Submodule.subset_span ⟨w, hw, rfl⟩, rfl⟩
  have le_U : W ≤ U := fun w hw => by simpa using development_conj_mem_iff.1 (constant (mem hw)) 1
  -- Hence `V` contains `S`, whose dimension is at least that of `V`.
  have le : S ≤ V := Submodule.span_le.2 (image_subset_iff.2 le_U)
  have eq : S = V := Submodule.eq_of_le_of_finrank_le le (Submodule.finrank_map_le ..)
  exact development_conj_mem_iff.1 (eq.ge (mem hb)) γ

end DensePatch
