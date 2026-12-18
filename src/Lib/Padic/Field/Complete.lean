import Lib.Padic.Period.Tilt
import Lib.Padic.Place.Basic
import Lib.Padic.Ring.Rationalization
import Lib.Valuation.NormedField

/-!
# Complete algebraically closed fields over `ℚ_p`, and their ultraproducts

This file constructs fields like `ℂ_p` and embeddings between them. A *complete field*
(`CompleteField p`) means a complete algebraically closed field with a `p`-adic norm, that is, a
nonarchimedean one with `|p| = 1 / p`. An embedding is given by a ring map `f` of the valuation
rings; its extension `f.rationalize` to the fields, got by inverting `p`, is an isometry
(`norm_rationalize`). The completion of an algebraically closed field with a `p`-adic norm is a
complete field, by Krasner's lemma (`exists_completion`).

The main result (`exists_limit`) concerns complete fields `K s` and an ultrafilter on the indices
`s`. There are a complete field `L` and a ring map from the product of the valuation rings of the
`K s` to that of `L`, such that the norm of the image of a family is the limit of its norms
(`Limit`) and the image contains the open unit ball. For the proof, divide the product by the
families that tend to zero, pass to the fraction field, which is algebraically closed, and complete.
The file is used in `Lib.Padic.Field.Generic` and `New.Period.Crystalline`.

Reference: Bosch, Güntzer, Remmert, Non-Archimedean Analysis, 1984; Ben Yaacov, Model theoretic
properties of metric valued fields, 2009, §§1-2.
-/

open Filter IsLocalRing IsUltrametricDist NormedField Topology
open scoped NNReal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- A complete and algebraically closed field with a `p`-adic norm, such as `ℂ_p`. The field is
bundled with its structure so that statements can quantify over all such fields. -/
structure CompleteField where
  /-- The field. -/
  carrier : Type
  [normedField : NormedField carrier]
  [completeSpace : CompleteSpace carrier]
  [isAlgClosed : IsAlgClosed carrier]
  /-- The norm is nonarchimedean, and `‖p‖ = 1 / p`. -/
  isPadic : (toAbsoluteValue carrier).IsPadic p

/-- A `p`-adic place `v` of `ℂ` is a field isomorphism from `ℂ` to `ℂ_p`. This is the field `ℂ` with
the norm pulled back along it; its closed unit ball is the valuation ring `v.ring` of the place. -/
def PadicPlace.completeField (v : PadicPlace p) : CompleteField p where
  carrier := ℂ
  normedField := .induced ℂ ℂ_[p] v v.injective
  completeSpace :=
    (@completeSpace_congr _ _ (_) _ _ (isUniformEmbedding_comap v.injective)).2 inferInstance
  isPadic := v.isPadic_abs

namespace CompleteField

attribute [instance] normedField completeSpace isAlgClosed

instance : CoeSort (CompleteField p) Type := ⟨carrier⟩

variable (C K L : CompleteField p)

instance : IsUltrametricDist K :=
  isUltrametricDist_of_isNonarchimedean_norm K.isPadic.isNonarchimedean

instance : CharZero K := K.isPadic.charZero

/-- The valuation ring of `K`: its closed unit ball `{a | ‖a‖ ≤ 1}`. Its elements are called
integral. -/
abbrev ring : ValuationSubring K := unitBall K

variable {K} in
omit [Fact p.Prime] in
/-- The units of the valuation ring are its elements of norm one. -/
theorem isUnit_iff {a : K.ring} : IsUnit a ↔ ‖a‖ = 1 :=
  (residue_ne_zero_iff_isUnit a).symm.trans (residue_ne_zero_iff a)

instance : IsPadicRing p K.ring where
  toIsAdicComplete := isAdicComplete_span K.isPadic.apply_prime_lt_one

omit [Fact p.Prime] in
theorem valuation_natCast_lt_one : K.ring.valuation p < 1 :=
  (K.ring.valuation_lt_one_iff p).1 (Fact.out : ¬IsUnit (p : K.ring))

/-- The field arises from its valuation ring by inverting `p`. -/
instance : IsRationalization K.ring K := ValuationRing.isRationalization p

variable {C K L}

/-- A map `f` of valuation rings extends to the fields by inverting `p`, as `f.rationalize`. -/
@[simp] theorem rationalize_coe (f : K.ring →+* L.ring) (a : K.ring) :
    f.rationalize (a : K) = (f a : L) := f.rationalize_algebraMap a

/-- The extension to the fields of a ring map of valuation rings is an isometry. -/
@[simp] theorem norm_rationalize (f : K.ring →+* L.ring) (a : K) : ‖(f.rationalize a : L)‖ = ‖a‖ :=
  L.isPadic.apply_map_eq K.isPadic _ (fun a le ↦ rationalize_coe f ⟨a, le⟩ ▸ (f _).2) a

/-- An integral element in the image of `K` is the image of an integral element of `K`. -/
theorem mem_range_of_rationalize_eq {f : K.ring →+* L.ring} {a : K} {b : L.ring}
    (eq : f.rationalize a = (b : L)) : b ∈ Set.range f := by
  lift a to K.ring using (norm_rationalize f a).ge.trans ((congrArg norm eq).trans_le b.2)
  exact ⟨a, by simpa using eq⟩

/-- A ring map between the valuation rings of complete fields preserves norms. -/
@[simp high] theorem norm_apply (f : K.ring →+* L.ring) (a : K.ring) : ‖f a‖ = ‖a‖ := by
  simpa only [rationalize_coe] using! norm_rationalize f a

instance (j : K.ring →+* L.ring) : IsLocalHom j :=
  ⟨by simp [isUnit_iff]⟩

/-- Each isometry of complete fields comes from a map of the valuation rings. -/
theorem exists_rationalize_eq (g : K →+* L) (isometry : ∀ a, ‖g a‖ = ‖a‖) :
    ∃ f : K.ring →+* L.ring, f.rationalize = g :=
  ⟨g.restrict K.ring L.ring fun a (le : ‖a‖ ≤ 1) ↦ (isometry a).trans_le le,
    RingHom.rationalize_eq_of_map_algebraMap fun _ ↦ rfl⟩

/-- Extension of isometries. Let the field `Ω` be algebraic over a subring `R`, and let `f` embed it
densely in `K`. Let `g : R → L` be a ring map with `‖g a‖ = ‖f a‖` on `R`. Then there is a map `σ`
of the valuation rings of `K` and `L` whose extension to the fields takes `f a` to `g a` for all
`a ∈ R`. -/
theorem exists_extension_of_denseRange {R Ω : Type} [CommRing R] [IsDomain R]
    [Field Ω] [Algebra R Ω]
    [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω] {f : Ω →+* K} (dense : DenseRange f) (g : R →+* L)
    (same : ∀ a, ‖f (algebraMap R Ω a)‖ = ‖g a‖) :
    ∃ σ : K.ring →+* L.ring, ∀ a, σ.rationalize (f (algebraMap R Ω a)) = g a := by
  -- An isometry is injective, so it extends to the field of fractions `E`.
  have injective : Function.Injective g :=
    (injective_iff_map_eq_zero g).2 fun a zero ↦ by simpa [zero] using same a
  let E := FractionRing R
  let := FractionRing.liftAlgebra R Ω
  let g' : E →+* L := IsFractionRing.lift injective
  have fractions (x : E) : ‖f (algebraMap E Ω x)‖ = ‖g' x‖ := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective R x
    simp [g', ← IsScalarTower.algebraMap_apply, same]
  -- From there it extends to an isometry `τ` from `K` to `L`.
  have : Algebra.IsAlgebraic E Ω := .extendScalars (IsFractionRing.injective R E)
  obtain ⟨τ, isometry, value⟩ := K.isPadic.exists_isometry_comp_eq L.isPadic dense g' fractions
  obtain ⟨σ, rfl⟩ := exists_rationalize_eq τ isometry
  exact ⟨σ, fun a ↦ by simpa [g', ← IsScalarTower.algebraMap_apply] using value (algebraMap R E a)⟩

open UniformSpace Completion in
/-- An algebraically closed field with a `p`-adic absolute value `w` embeds densely and
isometrically in a complete algebraically closed field, its completion. -/
theorem exists_completion {Ω : Type} [Field Ω] [IsAlgClosed Ω] {w : AbsoluteValue Ω ℝ}
    (hw : w.IsPadic p) :
    ∃ (K : CompleteField p) (f : Ω →+* K), (∀ a, ‖f a‖ = w a) ∧ DenseRange f := by
  -- Give `Ω` the norm `w`. Its completion has a `p`-adic norm.
  let := w.toNormedField
  have : IsUltrametricDist Ω := isUltrametricDist_of_isNonarchimedean_norm hw.isNonarchimedean
  have : IsUltrametricDist (Completion Ω) := .of_normedAlgebra Ω
  have norm (a : Ω) : ‖coeRingHom a‖ = w a := norm_coe a
  have padic : (toAbsoluteValue (Completion Ω)).IsPadic p :=
    ⟨Fact.out, norm_add_le_max, by simpa [hw.apply_prime] using! norm p⟩
  -- By Krasner's lemma it is algebraically closed.
  have := padic.charZero
  let : NontriviallyNormedField (Completion Ω) := .ofNormNeOne padic.isNontrivial
  have : IsAlgClosed (Completion Ω) := .of_denseRange (K := Ω) denseRange_coe
  exact ⟨⟨_, padic⟩, coeRingHom, norm, denseRange_coe⟩

/-- For an embedding `ℓ` of a field `F` in `L`, the algebraic closure of `F` embeds densely in a
complete algebraically closed field `C` that induces on `F` the same norm as `ℓ`. -/
theorem exists_denseRange {F : Type} [Field F] (ℓ : F →+* L) : ∃ (C : CompleteField p)
    (f : AlgebraicClosure F →+* C), DenseRange f ∧ ∀ a, ‖f (algebraMap F _ a)‖ = ‖ℓ a‖ := by
  obtain ⟨g, rfl⟩ := IsAlgClosed.exists_comp_eq_of_injective (AlgebraicClosure F) ℓ.injective
  obtain ⟨C, f, norm, dense⟩ := exists_completion (L.isPadic.comp g)
  exact ⟨C, f, dense, fun _ ↦ norm _⟩

/-- Let `ℓ` embed a field `F` in `L`. Among the embeddings of `F` in complete algebraically closed
fields that induce on `F` the same valuation ring as `ℓ`, there is one, `ρ : F → C`, through which
all the others factor. In the proof, `C` is the completion of the algebraic closure of `F`. -/
theorem exists_initial_embedding {F : Type} [Field F] (ℓ : F →+* L) :
    ∃ (C : CompleteField p) (ρ : F →+* C), C.ring.comap ρ = L.ring.comap ℓ ∧
      ∀ {L' : CompleteField p} {ℓ' : F →+* L'}, L'.ring.comap ℓ' = L.ring.comap ℓ →
        ∃ f : C.ring →+* L'.ring, f.rationalize.comp ρ = ℓ' := by
  obtain ⟨C, f, dense, norm⟩ := exists_denseRange ℓ
  refine ⟨C, f.comp (algebraMap ..), SetLike.ext fun a ↦ iff_of_eq congr($(norm a) ≤ 1),
    fun {L' ℓ'} same ↦ ?_⟩
  -- The valuation ring determines the norm, so `ℓ'` is an isometry.
  have isometry : ∀ a, ‖ℓ a‖ = ‖ℓ' a‖ := L.isPadic.apply_map_eq (L'.isPadic.comp ℓ') ℓ same.le
  obtain ⟨σ, eq⟩ := exists_extension_of_denseRange dense ℓ' fun a ↦ (norm a).trans (isometry a)
  exact ⟨σ, RingHom.ext eq⟩

/-! ### Limits -/

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → CompleteField p}

variable (𝒰 K) in
/-- An isometric embedding in `L` of the metric ultraproduct of the fields `K s` along the
ultrafilter `𝒰`. It is given as a ring map from the product of their valuation rings to that of `L`,
under which norms converge. The image of a family is called its *limit*; if all `K s` are `L`, it
need not be the limit in the topology of `L`. -/
structure Limit (L : CompleteField p) where
  /-- The ring map that takes a family of integral elements `y s ∈ K s` to its limit in `L`. -/
  ring : (∀ s, (K s).ring) →+* L.ring
  /-- The norm of the limit is the limit of the norms. -/
  tendsto y : Tendsto (‖y ·‖) 𝒰 (𝓝 ‖ring y‖)

namespace Limit

/-- A map `j` from the valuation ring of `K` to that of `L`, as an embedding in `L` of the
ultraproduct with the single factor `K`. -/
def ofHom {K : CompleteField p} (j : K.ring →+* L.ring) : Limit (pure ()) (fun _ ↦ K) L where
  ring := j.comp (Pi.evalRingHom _ ())
  tendsto y := by simpa using tendsto_pure_nhds (‖y ·‖) ()

omit [Fact p.Prime]

variable (π : Limit 𝒰 K L) {y y' : ∀ s, (K s).ring}

/-- The distance between the terms of two families tends, along the ultrafilter, to the distance
between their images in `L`. -/
theorem tendsto_sub (y y' : ∀ s, (K s).ring) :
    Tendsto (fun s ↦ ‖y s - y' s‖) 𝒰 (𝓝 ‖π.ring y - π.ring y'‖) :=
  map_sub π.ring y y' ▸ π.tendsto _

/-- Families that agree on a set of the ultrafilter have the same image in `L`. -/
theorem congr (eq : ∀ᶠ s in 𝒰, y s = y' s) : π.ring y = π.ring y' :=
  eq_of_norm_sub_eq_zero <| tendsto_nhds_unique (π.tendsto_sub ..)
    (tendsto_const_nhds.congr' (eq.mono fun s eq ↦ by simp [eq]))

/-- If the quotient in `L` of the images of two families has norm less than one, then it is itself
the image of a family of integral elements. -/
theorem exists_div_eq (lt : ‖(π.ring y / π.ring y' : L)‖ < 1) :
    ∃ z, (π.ring y / π.ring y' : L) = π.ring z := by
  obtain zero | ne := eq_or_ne (π.ring y' : L) 0
  · exact ⟨0, by simp [zero]⟩
  -- For almost all `s` we have `‖y s‖ < ‖y' s‖`, so `y s = z s * y' s` with `z s` integral.
  rw [norm_div, div_lt_one (norm_pos_iff.2 ne)] at lt
  have most : ∀ᶠ s in 𝒰, ∃ z, y s = z * y' s := ((π.tendsto y).eventually_lt (π.tendsto y') lt).mono
    fun s lt ↦ exists_eq_mul_left_of_dvd ((Valuation.valuationSubring.integers _).dvd_of_le lt.le)
  obtain ⟨z, eq⟩ := skolem.1 most
  exact ⟨z, div_eq_of_eq_mul ne (by simp [π.congr (y' := z * y') eq])⟩

/-- If the quotients of elements of the image of `π.ring` are dense in `L`, then this image contains
every element of `L` of norm less than one. -/
theorem exists_ring_eq [Fact p.Prime] (dense : Dense {x : L | ∃ a b, π.ring a / π.ring b = x}) {x} :
    ‖x‖ < 1 → ∃ y, π.ring y = x := by
  -- The product is `p`-adically complete. So it is enough to write `x` as a limit plus `p` times an
  -- element of norm less than one. A quotient near `x` has norm less than one, so it is a limit.
  refine π.ring.toAddMonoidHom.mem_range_of_eq_add_mul (p := p) (P := (‖·‖ < 1)) fun x small ↦ ?_
  have near : IsOpen {z : L | ‖z‖ < 1 ∧ ‖(x - z) / p‖ < 1} := by
    apply IsOpen.and <;> exact isOpen_lt (by fun_prop) continuous_const
  obtain ⟨_, ⟨a, b, rfl⟩, lt, close⟩ := dense.exists_mem_open near ⟨x, small, by simp⟩
  obtain ⟨y, eq⟩ := π.exists_div_eq lt
  exact ⟨y, ⟨_, close.le⟩, close, Subtype.ext (by simp [eq, mul_div_cancel₀, NeZero.ne p])⟩

variable {J : Set I} (large : J ∈ 𝒰)

/-- The ultrafilter that `𝒰` induces on one of its members. -/
abbrev _root_.Ultrafilter.restrict : Ultrafilter J := 𝒰.comap Subtype.val_injective (by simpa)

/-- The embedding `π` of an ultraproduct, with the index set cut down to a member `J` of the
ultrafilter. A family indexed by `J` is sent to the image under `π` of any extension of it to all
indices. -/
def restrict : Limit (𝒰.restrict large) (K ·) L :=
  let ρ := RingHom.pi fun s : J ↦ Pi.evalRingHom (fun s ↦ (K s).ring) s
  have onto : Function.Surjective ρ := Subtype.surjective_restrict _
  have kills : RingHom.ker ρ ≤ RingHom.ker π.ring := fun y (zero : ρ y = 0) ↦
    (π.congr (mem_of_superset large (congr_fun zero ⟨·, ·⟩))).trans (map_zero _)
  { ring := ρ.liftOfSurjective onto ⟨π.ring, kills⟩
    tendsto := onto.forall.2 fun y ↦ by
      simpa only [ρ.liftOfSurjective_comp_apply] using! (π.tendsto y).comp tendsto_comap }

/-- Restricting a family to a set of the ultrafilter does not change its image in `L`. -/
theorem ring_restrict (y : ∀ s, (K s).ring) : (π.restrict large).ring (y ·) = π.ring y :=
  RingHom.liftOfSurjective_comp_apply ..

end Limit

variable (𝒰 K)

omit [Fact p.Prime] in
/-- The limit of the norms along an ultrafilter is a valuation on the product of the valuation
rings. -/
theorem exists_valuation_tendsto :
    ∃ u : Valuation (∀ s, (K s).ring) ℝ≥0, ∀ a, Tendsto (‖a ·‖₊) 𝒰 (𝓝 (u a)) := by
  -- The norms lie in a compact interval. The axioms pass to the limit.
  have converges (a : ∀ s, (K s).ring) : ∃ t ∈ Set.Icc 0 1, Tendsto (‖a ·‖₊) 𝒰 (𝓝 t) :=
    isCompact_Icc.ultrafilter_le_nhds' (𝒰.map _) (univ_mem' (f := 𝒰.1) fun s ↦ ⟨zero_le, (a s).2⟩)
  choose t _ tendsto using converges
  refine ⟨{
    toFun := t
    map_zero' := tendsto_nhds_unique (tendsto 0) (by simp)
    map_one' := tendsto_nhds_unique (tendsto 1) (by simp)
    map_mul' a b := tendsto_nhds_unique (tendsto _) (by simpa using (tendsto a).mul (tendsto b))
    map_add_le_max' a b := ?_ }, tendsto⟩
  exact le_of_tendsto_of_tendsto' (tendsto _) ((tendsto a).max (tendsto b))
    fun s ↦ nnNorm_add_le_max ..

open Polynomial in
/-- The metric ultraproduct of complete algebraically closed fields `K s` has an isometric embedding
`π` in a complete algebraically closed field `L` such that every element of `L` of norm less than
one is the image of a family of integral elements. -/
theorem exists_limit :
    ∃ (L : CompleteField p) (π : Limit 𝒰 K L), ∀ x, ‖x‖ < 1 → ∃ y, π.ring y = x := by
  -- The limit `u` of the norms extends to the fraction field `Ω` of the product modulo its support.
  obtain ⟨u, tendsto⟩ := exists_valuation_tendsto 𝒰 K
  let Ω := FractionRing (_ ⧸ u.supp)
  let ρ := (algebraMap _ Ω).comp (Ideal.Quotient.mk u.supp)
  obtain ⟨w, comap⟩ := (u.onQuot le_rfl).exists_comap_eq_of_isFractionRing Ω u.supp_quot_supp
  have value (a) : u a = w (ρ a) := congr($comap (.mk _ a)).symm
  simp only [value, ← NNReal.tendsto_coe] at tendsto
  have normalized : w (ρ p) = (p : ℝ)⁻¹ := tendsto_nhds_unique (tendsto p)
    (tendsto_const_nhds.congr fun s ↦ (K s).isPadic.apply_prime.symm)
  -- This field is algebraically closed, as monic polynomials over the product have roots.
  have := nonempty_of_neBot 𝒰.1
  have : IsAlgClosed Ω := .fractionRing_of_exists_isRoot fun {f} monic irreducible ↦ by
    obtain ⟨g, rfl, degree, monic'⟩ := lifts_and_natDegree_eq_and_monic
      (map_surjective _ Ideal.Quotient.mk_surjective f) monic
    obtain ⟨x, root⟩ := IsClosedPerfectoid.exists_isRoot p monic'
      (degree ▸ monic.natDegree_pos.2 irreducible.ne_one)
    exact ⟨_, root.map _⟩
  -- The limit of a family is its image in the completion `L`.
  have padic : w.toAbsoluteValue.IsPadic p := ⟨Fact.out, w.map_add, by simpa using! normalized⟩
  obtain ⟨L, f, norm : ∀ a, ‖f a‖ = w a, dense⟩ := exists_completion padic
  simp only [← norm] at tendsto
  have integral (y) : f (ρ y) ∈ L.ring := le_of_tendsto' (tendsto y) fun s ↦ (y s).2
  let π : Limit 𝒰 K L := ⟨(f.comp ρ).codRestrict _ integral, tendsto⟩
  -- The elements of the dense subfield `Ω` are quotients of limits.
  refine ⟨L, π, fun _ ↦ π.exists_ring_eq (dense.mono ?_)⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨⟨a⟩, ⟨b⟩, -, rfl⟩ := IsFractionRing.div_surjective (_ ⧸ u.supp) z
  exact ⟨a, b, (map_div₀ f ..).symm⟩

end CompleteField
