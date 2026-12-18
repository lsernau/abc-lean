import Lib.Padic.Place.Liouville
import Lib.NumberField.Discriminant.SmallField
import Lib.Lie.Padic.Group
import Lib.Hermitian.SliceConjugation.Stable
import Lib.Group.Congruence
import Lib.Hermitian.Adele.Marking
import Lib.Lie.Padic.Exponential
import Lib.Hermitian.Slice.DerivedMumfordTate

/-!
# The `l`-adic Lie algebra of the Galois image

This file defines the `l`-adic Galois representation at a point of a Shimura variety of adjoint type
and the Lie algebra of its image, the object of the Tate and Mumford–Tate conjectures.
Here `D` is a Lie algebra `𝔤` over `ℤ` of rank `n` with a hermitian symmetric domain in `𝔤_ℝ`
(`HermitianDatum`), and `T` is a *congruence tower*: a projective model of an arithmetic quotient of
the domain, with an action of automorphisms of `ℂ` on its points and their level structures. The
letter `y` is a point of the domain, `k ⊆ ℂ` a field, `l` a prime and `v : ℂ ≃ ℂ_l` a place, which
embeds `ℚ_l` in `ℂ`.

If `y` is defined over the number field `k`, its markings (see below) form a homomorphism from
`Aut(ℂ/k)` to `Aut(𝔤 ⊗ 𝔸_f)` (`IsDefinedOver.markingHom`). The `l`-component of a marking is an
integral automorphism, so its `l`-adic logarithm is a derivation of `𝔤 ⊗ ℚ_l`, which is inner. The
span `𝔤_l` of these logarithms is a Lie subalgebra (`isSubalgebra_galoisLieAlgebra`). It does not
change under finite extension of the base field (`IsDefinedOver.galoisLieAlgebra_eq_span`), as a
power of each automorphism fixes a given number field. It normalises every rational subalgebra that
`y` normalises (`galoisLieAlgebra_le_normalizer`). The period bound (`New.Period`) uses these facts.

## Glossary

* *marking* (`CongruenceTower.Marking φ y y' u`): `φ ∈ Aut ℂ` carries `y` to `y'`, and `u ∈ Aut(𝔤 ⊗
  𝔸_f)` is its action on level structures. The group `T.K` of values is the congruence subgroup of
  level `T.M`.
* *Galois image* (`galoisImage k y`): the markings from `y` to `y` of the automorphisms fixing `k`.
* *action of a marking* (`padic`; `PadicPlace.actionAt`): its `l`-component as an invertible
  matrix over `ℚ_l`; the same over `ℂ`, through a place.
* *logarithm of a marking* (`log`, `logAt`): the vector whose adjoint is the `l`-adic logarithm of
  the action; the same in `𝔤_ℂ`.
* *Galois Lie algebra* `𝔤_l` (`galoisLieAlgebra`, `galoisLieAlgebraAt`): the span of the logarithms
  of the markings from `y` to `y`; its complex span at a place.

Reference: Ullmo, Yafaev, Mumford-Tate and generalised Shafarevich conjectures, 2013, §2.1, Def 2.6;
Serre, Abelian l-adic representations, 1968.
-/

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} (T : D.CongruenceTower) {l : ℕ} [Fact l.Prime]
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

/-- The *Galois image* at `y` over `k`: the markings from `y` to itself by automorphisms of `ℂ` that
fix `k` pointwise. It imitates the image of `Gal(k̄ / k)` on the Tate module of an abelian variety.
For `y` outside the domain it is the whole group. -/
def galoisImage (k : IntermediateField ℚ ℂ) (y : Fin n → ℝ) : Subgroup T.K where
  carrier := {u | y ∈ D.domain → ∃ σ ∈ fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ), T.Marking σ y y u}
  mul_mem' hu hv hy := by
    obtain ⟨σ, σ_fixes, marking_u⟩ := hu hy
    obtain ⟨τ, τ_fixes, marking_v⟩ := hv hy
    exact ⟨σ * τ, mul_mem σ_fixes τ_fixes, T.marking_trans marking_v marking_u⟩
  one_mem' hy := ⟨1, one_mem _, by simpa using T.marking_refl_act hy 1⟩
  inv_mem' hu hy := by
    obtain ⟨σ, fixes, marking⟩ := hu hy
    exact ⟨σ⁻¹, inv_mem fixes, T.marking_symm marking⟩

/-- The action of a group `H` of adelic matrices at the place `v` over `l`: the `l`-component, made
a complex matrix by the embedding `ℚ_l → ℂ` of `v`. For markings (`H = T.K`) it lets the Galois
action be compared with the complex Mumford–Tate algebra. -/
def _root_.PadicPlace.actionAt (v : PadicPlace l) {H : Subgroup (GL (Fin n) FiniteAdele)} :
    H →* GL (Fin n) ℂ :=
  (GeneralLinearGroup.map v.ofPadic).comp ((FiniteAdele.localPart l).comp H.subtype)

variable {T} {v : PadicPlace l}

/-! ### Markings at a prime -/

/-- The `l`-component of a marking of level `N` is congruent to `1` modulo `N`. -/
theorem norm_padic_sub_one_le {N : ℕ} {u : T.K} (hu : u ∈ T.K.level N) :
    ‖(T.padic l u).1 - 1‖ ≤ ‖(N : ℚ_[l])‖ :=
  matrixNorm_padicAbs.ge.trans (FiniteAdele.mem_congruenceSubgroup_iff_localPart.1 hu l).2

/-- At the level `l ^ 2` the `l`-component of a marking lies in the disc about `1` on which the
`l`-adic logarithm inverts the exponential. -/
theorem norm_padic_sub_one_lt {u : T.K} (hu : u ∈ T.K.level (l ^ 2)) :
    ‖(T.padic l u).1 - 1‖ < 1 / l :=
  norm_sub_one_lt_one_div (FiniteAdele.mem_congruenceSubgroup_iff_localPart.1 hu l)

/-- Every marking is `1` modulo `4`. -/
theorem mem_level_two_sq (u : T.K) : u ∈ T.K.level (2 ^ 2) :=
  Subgroup.level_anti T.four_dvd (show u ∈ T.K.level T.M from u.2.2)

/-- The `l`-component of a marking is an automorphism of `𝔤 ⊗ ℚ_l`. -/
theorem padic_mem_autGroup (u : T.K) : T.padic l u ∈ D.autGroup ℚ_[l] :=
  u.2.1.map (FiniteAdele.component l)

/-- Markings act on `𝔤_ℂ` by automorphisms of the Lie algebra. -/
theorem actionAt_mem_autGroup (v : PadicPlace l) (u : T.K) : v.actionAt u ∈ D.autGroup ℂ :=
  (padic_mem_autGroup u).map v.ofPadic

/-- If a marking maps `U ⊗ 𝔸_f` onto `V ⊗ 𝔸_f`, then its action at any place of `ℂ` maps `U_ℂ` into
`V_ℂ`. -/
theorem _root_.Submodule.IsAdelicImage.actionAt_mulVec_mem {u : T.K} {U V : Submodule ℚ (Fin n → ℚ)}
    (image : U.IsAdelicImage u.1 V) (v : PadicPlace l) {a : Fin n → ℂ} (ha : a ∈ U.complexSpan) :
    (v.actionAt u).1 *ᵥ a ∈ V.complexSpan :=
  (image.smul_piBaseChange (v.ofPadic.comp (FiniteAdele.component l))).le ⟨a, ha, rfl⟩

/-! ### The marking of an automorphism -/

/-- The Galois representation at a point `y` defined over `k`: it sends `φ ∈ Aut(ℂ/k)` to its unique
marking from `y` to `y`. It is the analogue of the adjoint of the action on the Tate module of an
abelian variety. -/
def IsDefinedOver.markingHom (hy : T.IsDefinedOver k y) : (ℂ ≃ₐ[k] ℂ) →* T.K :=
  have marking (φ : ℂ ≃ₐ[k] ℂ) := (hy.exists_marking (σ := φ) φ.commutes).choose_spec
  .mk' _ fun φ ψ ↦ eq_of_marking (marking (φ * ψ)) (T.marking_trans (marking ψ) (marking φ))

/-- The value of the Galois representation at `φ` is a marking of `φ` from `y` to `y`. -/
theorem IsDefinedOver.marking_markingHom (hy : T.IsDefinedOver k y) (φ : ℂ ≃ₐ[k] ℂ) :
    T.Marking φ.toRingEquiv y y (hy.markingHom φ) :=
  (hy.exists_marking (σ := φ) φ.commutes).choose_spec

/-- Each element of the Galois image over an extension `L` of `k` is the value of the Galois
representation at an automorphism that fixes `L`. -/
theorem IsDefinedOver.exists_markingHom_eq (hy : T.IsDefinedOver k y) {L : IntermediateField ℚ ℂ}
    (le : k ≤ L) {u : T.K} (hu : u ∈ T.galoisImage L y) :
    ∃ φ ∈ fixingSubgroup (ℂ ≃ₐ[k] ℂ) (L : Set ℂ), hy.markingHom φ = u :=
  let ⟨φ, fixes, marking⟩ := hu hy.mem
  ⟨.ofRingEquiv (f := φ) fun a ↦ fixes ⟨a, le a.2⟩, fixes,
    eq_of_marking (hy.marking_markingHom _) marking⟩

/-- The Galois representation over `k` takes values in the Galois image over `k`. -/
theorem IsDefinedOver.markingHom_mem_galoisImage (hy : T.IsDefinedOver k y) (φ : ℂ ≃ₐ[k] ℂ) :
    hy.markingHom φ ∈ T.galoisImage k y :=
  fun _ ↦ ⟨φ.toRingEquiv, φ.commutes, hy.marking_markingHom φ⟩

/-- The Galois image keeps the complex span of each rational subalgebra that `y` normalises. -/
theorem actionAt_mulVec_mem_complexSpan {U : Submodule ℚ (Fin n → ℚ)} {u : T.K}
    (hU : D.IsNormalisedSubalgebra U y) (hu : u ∈ T.galoisImage k y) :
    ∀ a ∈ U.complexSpan, (v.actionAt u).1 *ᵥ a ∈ U.complexSpan :=
  have ⟨_, _, marking⟩ := hu hU.mem
  fun _ ↦ (marking.isAdelicImage_self hU).actionAt_mulVec_mem v

/-! ### Logarithms -/

/-- The `l`-component of a marking is an integral automorphism, so it has an `l`-adic logarithm
(`HasPadicLog`: the limit of `(g ^ k! - 1) / k!`). This is a derivation, and it is inner as the
Killing form is nondegenerate. -/
theorem exists_hasPadicLog (u : T.K) : ∃ a, HasPadicLog l (T.padic l u).1 (D.ad ℚ_[l] a) :=
  -- The group of level `M` is compact.
  D.isKilling.exists_hasPadicLog_ad (padic_mem_autGroup u) <|
    (FiniteAdele.isCompact_congruenceSubgroup T.M.pos).exists_hasPadicLog u.2.2
      (ρ := FiniteAdele.localPart l) FiniteAdele.continuous_localPart

variable (T l) in
/-- The logarithm of a marking `u`: the vector `a` of `𝔤 ⊗ ℚ_l` such that `ad a` is the `l`-adic
logarithm of the `l`-component of `u`. It is unique, as `𝔤` has no centre. -/
def log (u : T.K) : Fin n → ℚ_[l] := (exists_hasPadicLog u).choose

variable (T v) in
/-- The logarithm of a marking as a vector of `𝔤_ℂ`, through the embedding `ℚ_l → ℂ` of the place
`v`. -/
abbrev logAt (u : T.K) : Fin n → ℂ := v.ofPadic ∘ T.log l u

variable {u : T.K} {m : ℕ}

/-- The adjoint of `log u` is the `l`-adic logarithm of the `l`-component of `u`. -/
theorem hasPadicLog (u : T.K) : HasPadicLog l (T.padic l u).1 (D.ad ℚ_[l] (T.log l u)) :=
  (exists_hasPadicLog u).choose_spec

/-- For each `m > 0`, the matrix `ad (log u)` is a polynomial in the action of `u ^ m`. -/
theorem ad_logAt_mem_adjoin_pow (pos : 0 < m) :
    D.ad ℂ (T.logAt v u) ∈ Algebra.adjoin ℂ {(v.actionAt u).1 ^ m} := by
  simpa only [D.map_ad, Matrix.map_pow, Set.image_singleton] using!
    map_mem_adjoin v.ofPadic ((hasPadicLog u).mem_adjoin_pow pos)

/-- The action of a marking `u` of level `l ^ 2` is a polynomial in `ad (log u)`. -/
theorem actionAt_mem_adjoin (v : PadicPlace l) (hu : u ∈ T.K.level (l ^ 2)) :
    (v.actionAt u).1 ∈ Algebra.adjoin ℂ {D.ad ℂ (T.logAt v u)} := by
  simpa only [D.map_ad, Set.image_singleton] using! map_mem_adjoin v.ofPadic
    ((hasPadicLog u).self_mem_adjoin (norm_padic_sub_one_lt hu))

/-- Some positive power of the action of any marking `u` is a polynomial in `ad (log u)`. -/
theorem exists_actionAt_pow_mem_adjoin (v : PadicPlace l) (u : T.K) :
    ∃ m > 0, (v.actionAt u).1 ^ m ∈ Algebra.adjoin ℂ {D.ad ℂ (T.logAt v u)} := by
  obtain ⟨m, pos, mem⟩ := (hasPadicLog (l := l) u).exists_pow_mem_adjoin
  refine ⟨m, pos, ?_⟩
  simpa only [D.map_ad, Matrix.map_pow, Set.image_singleton] using! map_mem_adjoin v.ofPadic mem

/-! ### The Galois Lie algebra -/

variable (T l y) in
/-- The *Galois Lie algebra* `𝔤_l` of `y`: the `ℚ_l`-span of the logarithms of all markings from `y`
to itself. It plays the part of the Lie algebra of the image of the `l`-adic Galois representation.
-/
def galoisLieAlgebra : Submodule ℚ_[l] (Fin n → ℚ_[l]) :=
  ((T.galoisImage ⊥ y).map (T.padic l)).padicLie (D.ad _)

variable (T v) in
/-- The complex span of the Galois Lie algebra `𝔤_l` in `𝔤_ℂ`, through the embedding `ℚ_l → ℂ` of
the place `v`. It allows comparison of different primes. -/
def galoisLieAlgebraAt (y : Fin n → ℝ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ ((v.ofPadic ∘ ·) '' T.galoisLieAlgebra l y)

/-- Every marking from `y` to `y` lies in the Galois image over `ℚ`. -/
theorem Marking.mem_galoisImage {φ : ℂ ≃+* ℂ} (marking : T.Marking φ y y u) :
    u ∈ T.galoisImage ⊥ y :=
  fun _ ↦ ⟨φ, by simp, marking⟩

/-- The logarithm of an element of the Galois image over any field lies in `𝔤_l`. -/
theorem log_mem_galoisLieAlgebra (hu : u ∈ T.galoisImage k y) :
    T.log l u ∈ T.galoisLieAlgebra l y :=
  have mem : u ∈ T.galoisImage ⊥ y := fun hy ↦
    have ⟨_, _, marking⟩ := hu hy
    marking.mem_galoisImage hy
  Subgroup.mem_padicLie ⟨u, mem, rfl⟩ (hasPadicLog u)

/-- The Galois Lie algebra `𝔤_l` does not depend on the base field. If the point `y` of the tower
`T` is defined over the number field `k`, then the logarithms of the values of the Galois
representation `markingHom` of `Aut(ℂ/k)` span `𝔤_l`. -/
theorem IsDefinedOver.galoisLieAlgebra_eq_span (hy : T.IsDefinedOver k y) :
    T.galoisLieAlgebra l y = .span ℚ_[l] (Set.range fun φ ↦ T.log l (hy.markingHom φ)) := by
  refine Submodule.span_eq_span ?_
    (Set.range_subset_iff.2 fun φ ↦ log_mem_galoisLieAlgebra (hy.markingHom_mem_galoisImage φ))
  rintro a ⟨_, ⟨u, hu, rfl⟩, log⟩
  -- The marking `u` belongs to some `σ`, and a power `σ ^ m` fixes the number field `k`.
  obtain ⟨σ, -, marking⟩ := hu hy.mem
  have := hy.finiteDimensional
  obtain ⟨m, pos, fixes⟩ := σ.exists_pow_mem_fixingSubgroup k
  obtain ⟨φ, -, eq : hy.markingHom φ = u ^ m⟩ :=
    hy.exists_markingHom_eq le_rfl fun _ ↦ ⟨σ ^ m, fixes, marking_pow marking m⟩
  have power : T.log l (hy.markingHom φ) = (m : ℚ_[l]) • a := by
    refine D.isKilling.ad_injective _ ((hasPadicLog _).unique ?_)
    rw [eq, map_pow, map_smul, Nat.cast_smul_eq_nsmul]
    exact log.pow m
  exact (Submodule.smul_mem_iff _ (mod_cast pos.ne')).1 (Submodule.subset_span ⟨φ, power⟩)

/-- The Galois image maps `𝔤_l` into itself. -/
theorem padic_mulVec_mem_galoisLieAlgebra (hu : u ∈ T.galoisImage ⊥ y) {a : Fin n → ℚ_[l]}
    (ha : a ∈ T.galoisLieAlgebra l y) : (T.padic l u).1 *ᵥ a ∈ T.galoisLieAlgebra l y :=
  D.mulVec_mem_padicLie (Subgroup.map_le_iff_le_comap.2 fun u _ ↦ padic_mem_autGroup u) _
    ⟨u, hu, rfl⟩ a ha

/-- The space `𝔤_l` is closed under the bracket. -/
theorem isSubalgebra_galoisLieAlgebra : (T.galoisLieAlgebra l y).IsSubalgebra :=
  D.isSubalgebra_padicLie (Subgroup.map_le_iff_le_comap.2 fun u _ ↦ padic_mem_autGroup u)

/-- If `y` normalises the rational subalgebra `U`, then `𝔤_l` lies in the `ℚ_l`-span of the
normaliser of `U`. -/
theorem galoisLieAlgebra_le_normalizer {U : Submodule ℚ (Fin n → ℚ)}
    (hU : D.IsNormalisedSubalgebra U y) :
    T.galoisLieAlgebra l y ≤ U.normalizer.piBaseChange ℚ_[l] := by
  refine (D.padicLie_le_normalizer ?_).trans D.transporter_piBaseChange.le
  -- Each element of the Galois image keeps `U ⊗ ℚ_l`.
  rintro _ ⟨u, hu, rfl⟩ a ha
  obtain ⟨σ, -, marking⟩ := hu hU.mem
  exact ((marking.isAdelicImage_self hU).smul_piBaseChange _).le ⟨a, ha, rfl⟩

/-! ### The complex span of the Galois Lie algebra -/

/-- The complex logarithm of an element of a Galois image lies in the complex span of `𝔤_l`. -/
theorem logAt_mem_galoisLieAlgebraAt (hu : u ∈ T.galoisImage k y) :
    T.logAt v u ∈ T.galoisLieAlgebraAt v y :=
  Submodule.subset_span ⟨_, log_mem_galoisLieAlgebra hu, rfl⟩

/-- An automorphism of `ℂ` that carries the embedding of `ℚ_l` at `v'` to that at `v` maps the
complex span of `𝔤_l` at `v'` into that at `v`. -/
theorem comp_mem_galoisLieAlgebraAt {v' : PadicPlace l} {φ : ℂ ≃+* ℂ}
    (carries : ∀ a, φ (v'.ofPadic a) = v.ofPadic a) {x : Fin n → ℂ}
    (hx : x ∈ T.galoisLieAlgebraAt v' y) : φ ∘ x ∈ T.galoisLieAlgebraAt v y := by
  simpa [galoisLieAlgebraAt, Set.image_image, Function.comp_def, carries] using
    Submodule.comp_mem_span_image (φ : ℂ →+* ℂ) hx

/-- If `𝔤_l` lies in `U ⊗ ℚ_l` for a rational subspace `U`, its complex span lies in `U_ℂ`. -/
theorem galoisLieAlgebraAt_le_complexSpan {U : Submodule ℚ (Fin n → ℚ)}
    (le : T.galoisLieAlgebra l y ≤ U.piBaseChange ℚ_[l]) :
    T.galoisLieAlgebraAt v y ≤ U.complexSpan :=
  let _ := v.ofPadic.toAlgebra
  (Submodule.piBaseChange_mono (L := ℂ) le).trans_eq (Submodule.piBaseChange_piBaseChange _)

/-- If `y` normalises the rational subalgebra `U`, the complex span of `𝔤_l` normalises `U_ℂ`. -/
theorem galoisLieAlgebraAt_le_normalizer {U : Submodule ℚ (Fin n → ℚ)}
    (hU : D.IsNormalisedSubalgebra U y) : T.galoisLieAlgebraAt v y ≤ U.complexSpan.normalizer :=
  (galoisLieAlgebraAt_le_complexSpan (galoisLieAlgebra_le_normalizer hU)).trans
    D.transporter_piBaseChange.ge

end HermitianDatum.CongruenceTower
