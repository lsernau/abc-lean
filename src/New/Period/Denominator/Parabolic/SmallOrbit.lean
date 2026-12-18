import New.Period.Denominator.Parabolic.PreservedParabolic
import New.Period.Translates.FewLattices.Main

/-!
# A second lattice has few Galois conjugates

The period bound is reduced to bounding a number `W` modulo which a parabolic subalgebra holds a
Galois orbit (`PreservedParabolic`). This file shows that Galois then preserves, over a field of
small degree, a second lattice; `ModulusBound` bounds `W` by comparing two such lattices. The model
is `Γ₀(W)`, which preserves `ℤ ⊕ W ℤ` besides `ℤ²`: conjugation by `diag(W, 1)` keeps its elements
integral. The notation is that of `Denominator.CrudeDenominator`, and `M ⊇ [mt, mt]` is the
envelope. An isogeny modulo a prime carries a rational torus to a torus at `y` (`AdaptedLift`, the
letter `Λ`). Let `h` and `ν` be gradings in it, `h` of bounded degrees and `ν` of degrees
`-1, 0, 1`, and let the Galois conjugates of `h` lie modulo `W` in the parabolic subalgebra of `ν`
(`IsModulus`). Let `𝔢` be a simple ideal of `M_ℂ` that commutes with neither (`IsParabolicDatum`).
The second lattice is `μ ^ (-ν) 𝒪ⁿ` at each finite place, where `μ ^ ν` multiplies the degree `k` of
`ν` by `μ ^ k`. Here `μ` lies on the unit circle, in a quadratic extension of the splitting field of
the torus that has small degree and discriminant, and `|μ| = |W|` up to a small factor at one place
over each prime of `W`, like `π / π̄` for `W = π π̄` (`IsUnitaryOfSize`); in `ModulusBound` it is
`λ`.

Main result (`IsParabolicDatum.exists_galoisImage_le_latticeStabilizer`): if `log W` is small, then
over a field of small degree Galois preserves the part in `𝔢` of this lattice. Indeed, the
conjugates of the projection onto the centraliser of `h` have a small denominator in each conjugate
lattice, and there are few such lattices (`ToralMark.hasFewLattices`). So the stabiliser of the
lattice has a small index. It is closed, hence open.
-/

open ConjAct Matrix Submodule PadicPlace AbsoluteValue

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n l : ℕ} [Fact l.Prime] {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale}
    {s : ℕ}
  {y : Fin n → ℝ}

open IntermediateField in
/-- Let `y` be defined over `k`, with degree and height at most `τ s` (`HasCrudeDenominator`). Let
the group `H` meet the Galois image at `y` in a closed subgroup of finite index at most `τ s`. Then
`H` contains the Galois image over some field of definition of `y` of degree at most `τ (s + 1)`. -/
theorem HasCrudeDenominator.exists_galoisImage_le {k} (crude : T.HasCrudeDenominator y σ τ s k)
    {H : Subgroup T.K}
    (closed : IsClosed (H.subgroupOf (T.galoisImage k y) : Set (T.galoisImage k y)))
    (index : H.relIndex (T.galoisImage k y) ∈ Set.Ioc 0 (τ s)) :
    ∃ k', T.DegreeHeightLE k' y (τ (s + 1)) ∧ T.galoisImage k' y ≤ H := by
  -- Markings give a continuous map `f` from `Gal(ℂ/k)` onto the Galois image. So the preimage `H'`
  -- of `H` has the same finite index and is closed, hence open.
  have hy := crude.degreeHeightLE
  let f := hy.markingHom.codRestrict _ hy.markingHom_mem_galoisImage
  have onto : Function.Surjective f := fun u ↦
    (hy.exists_markingHom_eq le_rfl u.2).imp fun _ h ↦ Subtype.ext h.2
  have continuous : Continuous f :=
    ((crude.isBoundedQuasiSplit.continuous_markingHom hy.1).subtype_mk _).subtype_mk _
  let H' := (H.subgroupOf (T.galoisImage k y)).comap f
  replace index : H'.index ∈ Set.Ioc 0 (τ s) := by rwa [Subgroup.index_comap_of_surjective _ onto]
  have : H'.FiniteIndex := ⟨index.1.ne'⟩
  have isOpen : IsOpen (H' : Set Gal(ℂ/k)) :=
    H'.isOpen_of_isClosed_of_finiteIndex (closed.preimage continuous)
  -- Take the fixed field `E` of the preimage.
  have := hy.finiteDimensional
  let E := fixedField H'
  have le : k ≤ E.restrictScalars ℚ := fun a ha ↦ E.algebraMap_mem ⟨a, ha⟩
  have : FiniteDimensional ℚ (E.restrictScalars ℚ) := .trans ℚ k E
  have finrank_le : Module.finrank ℚ E ≤ τ (s + 1) := by
    have := Module.Free.of_divisionRing k E
    have relative : Module.finrank k E ≤ τ s := (finrank_fixedPoints_le_index _).trans index.2
    grw [← Module.finrank_mul_finrank ℚ k E, relative, hy.finrank_le]
    small
  refine ⟨_, ⟨hy.1.mono le, finrank_le, (hy.mono (by small)).height_le⟩, fun u hu ↦ ?_⟩
  obtain ⟨φ, fixes, rfl⟩ := hy.exists_markingHom_eq le hu
  exact (fixingSubgroup_fixedField_of_isOpen isOpen).le fixes

namespace AdaptedLift

variable {k : IntermediateField ℚ ℂ} {M V : Submodule ℚ (Fin n → ℚ)}
  {Λ : T.AdaptedLift σ τ s k y M V} {v : PadicPlace l} {𝔢 : Submodule ℂ (Fin n → ℂ)}
  {h ν : Fin n → ℂ} {m N : ℕ} {μ : ℂˣ}

/-! The number `𝑑` bounds the degrees of the gradings in use, and `N` is a common denominator for
the torus (`IsCommonDenominator`). Its power `𝑄` clears the local bounds of this file. -/

local notation "𝑑" => τ.dim (s + 10 ^ 3)
local notation "𝑄" => N ^ (24 * 𝑑)

/-- If `|N| ≤ |μ| ≤ 1 / |N|` at `v`, then `N ^ 5` clears `μ ^ ν` and its inverse. -/
theorem IsParabolicDatum.isBoundedWithInverse (data : Λ.IsParabolicDatum 𝔢 1 ν)
    (common : Λ.IsCommonDenominator 𝑑 N) (unit : v.IsUnitUpTo N μ) :
    v.abs.IsBoundedWithInverse ((v.abs N)⁻¹ ^ 5) (Λ.valueMaps ν μ ⟨l, v⟩) := by
  simpa using
    common.isBoundedWithInverse data.mem_torus data.graded (B := 1) (by simpa using unit) le_rfl

/-- **The conjugates of `h` are bounded in the second lattice.** Let `h` and `ν` be gradings in the
torus of `Λ`, where `ν` has the degrees `-1, 0, 1` (`IsParabolicDatum`), and let `N` be a common
denominator for the torus. Let `t = μ ^ ν` multiply the degree `k` of `ν` by `μ ^ k`, where `|N W| ≤
|μ| ≤ 1 / |N|` at the place `v`. Let the conjugates `u h`, for `u` in the Galois image at `y`, lie
modulo `W` in the degrees `≥ 0` of `ν` (`PreservesParabolicAt`). Then `N ^ 6 t u h` is integral at
`v`. -/
theorem IsParabolicDatum.supNorm_le_of_preservesParabolicAt (data : Λ.IsParabolicDatum 𝔢 1 ν)
    (hh : Λ.IsParabolicDatum 𝔢 𝑑 h) (common : Λ.IsCommonDenominator 𝑑 N) {W : ℕ}
    (le_μ : v.abs (N * W : ℕ) ≤ v.abs μ) (μ_le : v.abs μ ≤ (v.abs N)⁻¹)
    (kept : Λ.PreservesParabolicAt v W h ν) {u} (hu : u ∈ T.galoisImage k y) :
    v.abs.supNorm ((Λ.valueMaps ν μ ⟨l, v⟩).1 *ᵥ (v.actionAt (u * Λ.w)).1 *ᵥ h) ≤
      (v.abs N)⁻¹ ^ 6 := by
  -- The map `t` multiplies the component of degree `j` of `x = u h` by `μ ^ j`.
  set b := (v.abs N)⁻¹
  have one_le : 1 ≤ b := (common.good v).one_le_bound
  have short := data.graded.actionAt v Λ.w
  set x := (v.actionAt (u * Λ.w)).1 *ᵥ h
  have part_le (j) : v.abs.supNorm (D.degreeProj (Λ.transport v ν) j *ᵥ x) ≤ b ^ 5 := by
    grw [(common.good v).supNorm_degreeProj_le
      (common.supNorm_le v _ data.mem_torus data.graded) short
      common.dim_lt.pos, common.supNorm_le v _ hh.mem_torus hh.graded,
      pow_succ b 4]
  refine short.supNorm_mulVec_le fun j hj ↦ ?_
  rw [D.gradingCocharacter_mulVec short (short.degreeProj_mulVec_mem j x), supNorm_smul, map_zpow₀]
  obtain rfl | rfl | rfl : j = -1 ∨ j = 0 ∨ j = 1 := by grind
  · -- The component of degree `-1` is a multiple of `W`, so of `μ / N`.
    have multiple : v.abs.supNorm (D.degreeProj (Λ.transport v ν) (-1) *ᵥ x) ≤ v.abs W := by
      simpa [x] using kept u hu
    have W_le : v.abs W ≤ b * v.abs μ := by simpa [b, le_inv_mul_iff₀, common.pos.ne'] using le_μ
    grw [multiple, W_le, ← le_self_pow₀ one_le (by simp)]
    simp [field]
  · grw [zpow_zero, one_mul, part_le, show 5 ≤ 6 by simp]
  · grw [zpow_one, part_le, μ_le, pow_succ' b 5]

variable (μ) in
/-- The *stabiliser of the second lattices*. Let `ν` be a grading in the rational torus of `Λ`,
`μ ^ ν` its value at `μ` (`valueMaps`), and `𝔢` a simple ideal that Galois preserves
(`IsParabolicDatum`). This is the group of the elements of the Galois image that preserve the norm
`z ↦ ‖μ ^ ν z‖` on `𝔢`, so the lattice `μ ^ (-ν) 𝒪ⁿ ∩ 𝔢`, at all places. Here `𝒪` is the valuation
ring of the place. For `𝔰𝔩₂` and `|μ| = |W|` think of the intersection with `Γ₀(W)`. -/
def IsParabolicDatum.latticeStabilizer (data : Λ.IsParabolicDatum 𝔢 1 ν) : Subgroup T.K :=
  .ofDiv {u ∈ T.galoisImage k y | ∀ w : WithPrime, ∀ z ∈ 𝔢,
    let t := Λ.valueMaps ν μ w
    w.v.abs.supNorm ((t * w.v.actionAt u).1 *ᵥ z) = w.v.abs.supNorm (t.1 *ᵥ z)} ⟨1, by simp⟩ <| by
      rintro u ⟨hu, keeps⟩ u' ⟨hu', keeps'⟩
      refine ⟨mul_mem hu (inv_mem hu'), fun w z hz ↦ ?_⟩
      -- Both `u` and `u'` keep the norm of `x = u'⁻¹ z`.
      have mem : (w.v.actionAt u'⁻¹).1 *ᵥ z ∈ 𝔢 :=
        Λ.actionAt_mulVec_mem data.toIsIdeal (inv_mem hu') z hz
      simpa [mul_assoc, -coe_units_inv] using (keeps w _ mem).trans (keeps' w _ mem).symm

/-- Let the automorphism `ψ` carry the place `v'` to `v`, and `μ ^ ν` to `μ' ^ ν` entry by entry.
Then it does the same to their images at these places, which are the conjugates by `Λ.w`. -/
theorem IsParabolicDatum.map_valueMaps (data : Λ.IsParabolicDatum 𝔢 1 ν) {v' : PadicPlace l}
    {F ψ μ'} (carries : v'.Carries F v ψ)
    (image : (D.gradingCocharacter ν μ).map ψ.toRingHom = D.gradingCocharacter ν μ') :
    (Λ.valueMaps ν μ ⟨l, v'⟩).map ψ.toRingHom = Λ.valueMaps ν μ' ⟨l, v⟩ := by
  simp only [← D.conj_gradingCocharacter data.graded (actionAt_mem_autGroup _ _), map_mul, map_inv,
    v.map_actionAt carries.abs_eq, image]

/-- An automorphism `φ` over the splitting field of the torus fixes `ν`, so takes `μ ^ ν` at the
place `v ∘ φ` to `(φ μ) ^ ν` at `v`. -/
theorem IsParabolicDatum.map_value (data : Λ.IsParabolicDatum 𝔢 1 ν) {φ : ℂ ≃+* ℂ}
    (fixes : ∀ z ∈ D.splittingField Λ.𝔷, φ z = z) :
    (Λ.valueMaps ν μ ⟨l, v.twist φ⟩).map φ.toRingHom =
      Λ.valueMaps ν (μ.map φ.toMonoidHom) ⟨l, v⟩ := by
  have fixed : φ.toRingHom ∘ ν = ν := funext fun i ↦
    fixes _ (apply_mem_splittingField (data.graded.mem_cocharacters data.mem_torus) i)
  -- Applied to entries, `φ` takes `μ ^ ν` to `(φ μ) ^ (φ ν)`.
  refine data.map_valueMaps (carries_twist fixes) ?_
  rw [data.graded.map_gradingCocharacter, fixed]
  rfl

/-- What preserves the lattices of `μ` preserves those of its conjugates `φ μ` over the splitting
field of the torus, as `φ` takes the lattice of `μ` at the place `v ∘ φ` to that of `φ μ` at `v`. -/
theorem IsParabolicDatum.latticeStabilizer_le (data : Λ.IsParabolicDatum 𝔢 1 ν) {φ : ℂ ≃+* ℂ}
    (fixes : ∀ z ∈ D.splittingField Λ.𝔷, φ z = z) :
    data.latticeStabilizer μ ≤ data.latticeStabilizer (μ.map φ.toMonoidHom) :=
  fun u ⟨hu, keeps⟩ ↦ by
  -- Applied to entries, `φ` turns norms at `v' = v ∘ φ` into norms at `v`.
  refine ⟨hu, ?_⟩
  rintro ⟨l, v⟩ z hz
  let v' := v.twist φ
  have norm (g : GL (Fin n) ℂ) :
      v'.abs.supNorm (g.1 *ᵥ φ.symm ∘ z) = v.abs.supNorm ((g.map φ.toRingHom).1 *ᵥ z) := by
    simp [v', supNorm, mulVec, dotProduct]
  -- It carries `μ ^ ν` and `u` along, and preserves `𝔢`.
  have action : (v'.actionAt u).map φ.toRingHom = v.actionAt u := v.map_actionAt fun _ ↦ rfl
  have mem : φ.symm ∘ z ∈ 𝔢 :=
    data.ringEquiv_comp_mem (fun z hz ↦ φ.symm_apply_eq.2 (fixes z hz).symm) z hz
  simpa only [norm, map_mul, action, data.map_value fixes, v'] using keeps ⟨l, v'⟩ _ mem

namespace IsParabolicDatum

/-! From here on `W` is a modulus for `h` and `ν` at the places `chosen l`
(`PadicPlace.chosen`). `X.K` is a quadratic extension of the splitting field of the torus in which
the primes of `W` split, and `F` is its totally real subfield; lattices are taken in
`𝔤 ⊗ F`. The number `μ ∈ X.K` lies on the unit circle and has `|μ| = |W|` at the `chosen l`, up to
the integer `m` (`size`). -/

variable (Θ : Λ.IsParabolicDatum 𝔢 1 ν) (hh : Λ.IsParabolicDatum 𝔢 (τ.dim (s + 10 ^ 3)) h)
  {W : ℕ} (modulus : Λ.IsModulus h ν W)
  {X : SplitQuadratic (D.splittingField Λ.𝔷) W} (size : X.IsUnitaryOfSize chosen m μ)

/-- The stabiliser of the lattices `μ ^ (-ν) 𝒪ⁿ ∩ 𝔢` is closed in the Galois image, as it is cut out
by equations between continuous functions. -/
theorem isClosed_latticeStabilizer :
    IsClosed ((Θ.latticeStabilizer μ).subgroupOf (T.galoisImage k y) : Set
      (T.galoisImage k y)) := by
  refine isClosed_of_closure_subset fun u hu ↦ ⟨u.2, ?_⟩
  rintro ⟨l, v⟩ z hz t
  -- Read in `ℂ_l`, the norm is the sup norm, and `u` acts by its `l`-component.
  let e := v.toRingHom
  have norm_eq (x : Fin n → ℂ) : v.abs.supNorm x = ‖e ∘ x‖ := supNorm_eq_norm (e ∘ x)
  have action : Continuous fun u : T.galoisImage k y ↦ (v.actionAt u.1).1.map e := by
    have component : Continuous fun u : T.galoisImage k y ↦ (FiniteAdele.localPart l u.1.1).1 :=
      FiniteAdele.continuous_localPart.comp (by fun_prop)
    simpa [e, actionAt, ofPadic, Matrix.map_map, Function.comp_def] using
      component.matrix_map (continuous_algebraMap ℚ_[l] ℂ_[l])
  -- So `‖t u z‖` is continuous in `u`, and the equation `‖t u z‖ = ‖t z‖` passes to the closure.
  have closed : IsClosed {u : T.galoisImage k y |
      v.abs.supNorm ((t * v.actionAt u.1).1 *ᵥ z) = v.abs.supNorm (t.1 *ᵥ z)} := by
    simp only [norm_eq, RingHom.comp_mulVec, Units.val_mul, Matrix.map_mul]
    exact isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ closed hu
  exact fun _ keeps ↦ keeps.2 ⟨l, v⟩ z hz

include Θ hh in
/-- Let `h` and `ν` be gradings in the torus of `Λ` with degrees at most `𝑑` and `1` in absolute
value (`hh`, `Θ`), let `N` be a common denominator for this torus, and put `t = μ ^ ν` at the place
`v` (`valueMaps`). The Galois conjugates of `h` are the `g w h`, for `g` in the Galois image and the
marking `w = Λ.w` of the isogeny. If all `N ^ 6 t g w h` are integral at `v`, then so is
`𝑄 t P t⁻¹`, with `𝑄 = N ^ (24 𝑑)`, for each conjugate `P` by such a `g w` of the projection onto
the centraliser of `h` (`IsBoundedBlock`). -/
theorem isBoundedBlock_proj_of_supNorm_le (common : Λ.IsCommonDenominator 𝑑 N) :
    let t := Λ.valueMaps ν μ ⟨l, v⟩
    (∀ g ∈ T.galoisImage k y,
      v.abs.supNorm (t.1 *ᵥ (v.actionAt (g * Λ.w)).1 *ᵥ h) ≤ (v.abs N)⁻¹ ^ 6) →
    Λ.IsBoundedBlock k v 𝑄 (D.proj (D.multipleDegrees 0 h)) t t := by
  -- The conjugate by `t g` projects onto the centraliser of the bounded grading `t x`, `x = g h`.
  intro t image g hg
  let x := (v.actionAt (g * Λ.w)).1 *ᵥ h
  have aut : t ∈ D.autGroup ℂ := D.gradingCocharacter_mem_autGroup (Θ.graded.actionAt ..)
  have graded : D.IsBoundedGrading 𝑑 (t.1 *ᵥ x) := (hh.graded.actionAt ..).map aut
  have good : D.HasGoodReductionUpTo v.abs 𝑑 ((v.abs N)⁻¹ ^ 6) :=
    (common.good v).mono (le_self_pow₀ (common.good v).one_le_bound (by simp))
  calc _ = v.abs.matrixNorm (toConjAct t • D.proj (D.multipleDegrees 0 x)) := by
        rw [D.conj_proj_degrees (actionAt_mem_autGroup v _)]
        rfl
    _ = v.abs.matrixNorm (D.proj (D.multipleDegrees 0 (t.1 *ᵥ x))) := by
        rw [D.conj_proj_degrees aut]
    _ ≤ ((v.abs N)⁻¹ ^ 6) ^ (4 * 𝑑) := good.matrixNorm_proj_multipleDegrees_le (image g hg) graded
    _ = (v.abs (𝑄 : ℕ))⁻¹ := by simp [← pow_mul, ← mul_assoc]

include Θ hh modulus in
/-- **The projection is bounded in each conjugate lattice.** Let `μ` have its size up to the common
denominator `N`, and let `mark.A` project onto the centraliser of `h` (`MarksDegrees`), with the
allowed denominator `𝑄`. For `u` in the Galois image, the maps `t = (μ ^ ν) ∘ u` define the lattice
`t⁻¹ 𝒪ⁿ`, a Galois conjugate of `μ ^ (-ν) 𝒪ⁿ`. Then `𝑄 W t` and `𝑄 W t⁻¹` are integral. In a basis
of this lattice, `𝑄` times each Galois conjugate of the projection is integral (`IsBoundedIn`). -/
theorem isBoundedIn_valueMaps [NumberField X.K] (common : Λ.IsCommonDenominator 𝑑 N)
    (size : X.IsUnitaryOfSize chosen N μ)
    {mark : Λ.ToralMark ⟨X.K ⊓ Complex.totallyReal, inf_le_right⟩ M}
    (marks : mark.MarksDegrees 0 h) (q_eq : mark.q = 𝑄) {u} (hu : u ∈ T.galoisImage k y) :
    mark.IsBoundedIn k (𝑄 * W) fun w ↦ Λ.valueMaps ν μ w * w.v.actionAt u := by
  -- The number `μ` is a unit up to `N W`, so the lattice has the denominator `𝑄 W`.
  have := Λ.isBoundedQuasiSplit.toIsCanonical
  let t := Λ.valueMaps ν μ
  have bounded (w : WithPrime) : w.v.abs.IsBoundedWithInverse (w.v.abs (𝑄 * W : ℕ))⁻¹ (t w) :=
    common.isBoundedWithInverse Θ.mem_torus Θ.graded size.isUnitUpTo
      (le := by grind [common.dim_lt])
  -- The map `μ ^ ν` is toral over the real subfield `F`, as `μ` lies on the unit circle.
  have toral : D.IsToral Λ.x (X.K ⊓ Complex.totallyReal) (D.gradingCocharacter ν μ).1 :=
    Λ.isTorusAt.isToral_gradingCocharacter Θ.mem_torus Θ.graded X.le_cmNumbers X.le size.mem
      size.norm_eq
  -- It remains to bound the projection at each place. As `ς = 1`, both copies use `t`.
  suffices block : ∀ w : WithPrime,
      Λ.IsBoundedBlock k w.v 𝑄 (D.proj (D.multipleDegrees 0 h)) (t w) (t w) by
    rw [← q_eq] at bounded block ⊢
    refine mark.isBoundedIn_valueMaps Λ.isAdapted Θ.mem_torus Θ.graded toral hu modulus.not_dvd
      bounded ?_
    rwa [marks.ς_eq, marks.A_eq]
  rintro ⟨l, v⟩
  by_cases below : l ∣ W ∧ Set.EqOn v.abs (chosen l).abs ↑(X.K ⊓ Complex.totallyReal)
  · -- Some `ψ` over `F` carries the chosen place to `v`. It fixes `μ ^ ν` and the projection.
    obtain ⟨ψ, carries⟩ := exists_carries below.2.symm
    have fixed : (D.gradingCocharacter ν μ).map ψ.toRingHom = D.gradingCocharacter ν μ :=
      Units.ext (toral.map_eq ψ carries.fixes)
    have image : (t ⟨l, chosen l⟩).map ψ.toRingHom = t ⟨l, v⟩ := Θ.map_valueMaps carries fixed
    -- At the chosen place the parabolic subalgebra is preserved.
    rw [← image]
    refine .map (Θ.isBoundedBlock_proj_of_supNorm_le hh common fun g hg ↦ ?_)
      (by simpa only [marks.A_eq] using mark.isToral) carries
    exact Θ.supNorm_le_of_preservesParabolicAt hh common size.isUnitUpTo.1 size.abs_le_inv
      (modulus.preserves l below.1) hg
  · -- Elsewhere `μ` is a unit up to `N`, so `t` is bounded.
    have unit : v.IsUnitUpTo N μ := size.isUnitUpTo_of_not_eqOn (not_and.1 below)
    refine Θ.isBoundedBlock_proj_of_supNorm_le hh common fun g _ ↦ ?_
    grw [(Θ.isBoundedWithInverse common unit).supNorm_mulVec_le,
      common.supNorm_le v _ hh.mem_torus hh.graded, ← pow_succ]

/-- Let the Galois conjugates of a matrix `mark.A` (`ToralMark`) be bounded in at most `R` lattices
of denominator `d` that differ on the simple ideal `𝔢` (`HasFewLattices`), and let all conjugates of
the lattice `μ ^ (-ν) 𝒪ⁿ` be among them. Then the stabiliser of `μ ^ (-ν) 𝒪ⁿ ∩ 𝔢` has
finite index at most `R` in the Galois image. -/
theorem relIndex_latticeStabilizer_le_of_hasFewLattices
    {E : D.WeilRestriction} {mark : Λ.ToralMark E M} {d R : ℕ} (few : mark.HasFewLattices k d R 𝔢)
    (bounded : ∀ u ∈ T.galoisImage k y,
      mark.IsBoundedIn k d fun w ↦ Λ.valueMaps ν μ w * w.v.actionAt u) :
    (Θ.latticeStabilizer μ).relIndex (T.galoisImage k y) ∈ Set.Ioc 0 R := by
  -- It suffices that each finite set `I` of cosets has at most `R` members.
  let Q := _ ⧸ (Θ.latticeStabilizer μ).subgroupOf (T.galoisImage k y)
  suffices card_le : ∀ I : Finset Q, I.card ≤ R by
    have := fintypeOfFinsetCardLe R card_le
    exact ⟨Nat.card_pos (α := Q), Nat.card_eq_fintype_card.trans_le (card_le .univ)⟩
  -- Let `u i` represent the coset `i`. Among more than `R` cosets, the lattices of two
  -- `μ ^ ν (u i)⁻¹` agree on `𝔢`. But then `(u i)⁻¹ u j` lies in the stabiliser, so `i = j`.
  intro I
  by_contra! many
  let u (i : I) : T.K := i.1.out.1
  have mem (i) : u i ∈ T.galoisImage k y := i.1.out.2
  obtain ⟨i, j, ne, agree⟩ := few _ (by simpa using many) fun i ↦ bounded (u i)⁻¹ (inv_mem (mem i))
  suffices (u i)⁻¹ * u j ∈ Θ.latticeStabilizer μ from
    ne (Subtype.ext (Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 this)))
  -- At the place `v` the `i`-th lattice is that of `t (u i)⁻¹`, `t = μ ^ ν`. Test with `x = u j z`.
  refine ⟨mul_mem (inv_mem (mem i)) (mem j), ?_⟩
  rintro ⟨l, v⟩ z hz t
  let x := (v.actionAt (u j)).1 *ᵥ z
  calc v.abs.supNorm ((t * v.actionAt ((u i)⁻¹ * u j)).1 *ᵥ z)
    _ = v.abs.supNorm ((t * v.actionAt (u i)⁻¹).1 *ᵥ x) := by simp [x, mul_assoc, -coe_units_inv]
    _ = v.abs.supNorm ((t * v.actionAt (u j)⁻¹).1 *ᵥ x) :=
      agree ⟨l, v⟩ x (Λ.actionAt_mulVec_mem Θ.toIsIdeal (mem j) z hz)
    _ = v.abs.supNorm (t.1 *ᵥ z) := by simp [x, mul_assoc, -coe_units_inv]

variable (small : X.K.IsSmallNumberField τ (s + 1000)) (m_le : m ≤ τ (s + 1000))
  (W_le : W ≤ 2 ^ τ s)
include hh modulus size small m_le W_le

/-- **The stabiliser has a small index.** Let `|μ| = |W|` up to the integer `m` (`IsUnitaryOfSize`).
Let `τ (s + 1000)` bound `m` and the discriminant of the CM field `X.K`, and `τ.dim (s + 1000)` its
degree (`IsSmallNumberField`). Let the modulus `W` (`IsModulus`) be at most `2 ^ τ s`. Then the
stabiliser of the lattices `μ ^ (-ν) 𝒪ⁿ ∩ 𝔢` has finite index at most `τ (s + 2000 + 10 ^ 10)` in
the Galois image. The bound is the number of lattices allowed by `hasFewLattices`; it is not
sharp. -/
theorem relIndex_latticeStabilizer_le :
    (Θ.latticeStabilizer μ).relIndex (T.galoisImage k y) ∈ Set.Ioc 0 (τ (s + 2000 + 10 ^ 10)) := by
  -- Let `N` be a small common denominator that `m` and `den M` divide. Its power `Q` clears the
  -- local bounds, and is small as the exponent is a term of `τ.dim`. The levels are not sharp.
  have := small.numberField
  have hT := Λ.isBoundedQuasiSplit
  obtain ⟨N, N_le : N ≤ τ (s + 1051), m_dvd : m ∣ N, den_dvd : D.den M ∣ N, common⟩ :=
    Λ.exists_den_dvd_isCommonDenominator size.pos m_le
  let Q := N ^ (24 * 𝑑)
  have Q_pos : 0 < Q := pow_pos common.pos _
  have Q_le : Q ≤ τ (s + 1900) := by
    norm_num only [Q]
    small [hT.dimAbsorbs_two_pow]
  replace den_dvd : D.den M ∣ Q := den_dvd.pow (by grind [τ.two_le_dim (s + 10 ^ 3)])
  -- The multiple `Q` of `N` is again a common denominator, so the projection onto the centraliser
  -- of `h` is a mark with the denominator `Q`. It is bounded in all conjugates of the lattice.
  have common_Q : Λ.IsCommonDenominator 𝑑 Q :=
    { common with pos := Q_pos, dvd := common.dvd.pow (by grind [common.dim_lt]) }
  obtain ⟨mark, q_eq : mark.q = Q, marks : mark.MarksDegrees 0 h⟩ :=
    common_Q.exists_marksDegrees X.le 0 hh.mem_torus hh.graded den_dvd
  have bounded (u) (hu : u ∈ T.galoisImage k y) :
      mark.IsBoundedIn k (Q * W) fun w ↦ Λ.valueMaps ν μ w * w.v.actionAt u :=
    Θ.isBoundedIn_valueMaps hh modulus common
      (size.of_dvd m_dvd common.pos) marks q_eq hu
  -- So it suffices that it is bounded in few lattices of the denominator `Q W`.
  suffices mark.HasFewLattices k (Q * W) (τ (s + 2000 + 10 ^ 10)) 𝔢 from
    Θ.relIndex_latticeStabilizer_le_of_hasFewLattices this bounded
  -- At all places off `p` the grading `h` does not commute with `𝔢`, so the projection has the two
  -- values `1` and `0` there.
  have two_values (w : WithPrime) (off : w.l ≠ Λ.p) :
      D.HasTwoValues (D.derivedMumfordTateAlgebra y).complexSpan 𝔢 0
        (toConjAct (w.v.actionAt Λ.w) • mark.A) :=
    marks.A_eq ▸ Λ.isAdapted.hasTwoValues_proj hT.toIsSmall Λ.degreeHeightLE.1 off
      Θ.toIsSimpleIdeal hh.mem_torus hh.graded
      (mt D.le_multipleDegrees_zero.1 (hh.moves off))
  -- All data are small at the level `s + 2000`, to which `hasFewLattices` adds `10 ^ 10`.
  have sizes : mark.IsSmall σ τ (s + 2000) k := { Λ.toHasCrudeDenominator.mono le_self_add with
    isSmallNumberField := (small.of_le inf_le_left).mono (by omega)
    size_le := Λ.size_le.trans (τ.mono (by omega))
    q_le := q_eq.le.trans (Q_le.trans (τ.mono (by omega))) }
  have den : Q * W ∈ Set.Ioc 0 (2 ^ τ (s + 2000)) := ⟨mul_pos Q_pos modulus.pos, by small⟩
  -- The conjugation `ς = 1` keeps `𝔢`, and the second value `c = 0` is small.
  have keeps : ∀ z ∈ 𝔢, mark.ς.symm ∘ z ∈ 𝔢 := marks.ς_eq ▸ fun _ ↦ id
  exact mark.hasFewLattices sizes Λ.toIsEnvelope den Θ.toIsSimpleIdeal
    keeps (c_mem := Size.zero_mem_smallPolyRoots) two_values

/-- **The lattice of `μ ^ ν` has few Galois conjugates on `𝔢`.** Let `ν` be a grading with the
degrees `-1, 0, 1`, and `h`, `𝔢` as in `IsParabolicDatum`. Let Galois preserve the parabolic
subalgebra of `ν` modulo `W ≤ 2 ^ τ s` at the places `chosen l`, in the sense of `IsModulus`. Let
`X.K` be a quadratic extension of the splitting field of the torus, and let `μ ∈ X.K` lie on the
unit circle with `|μ| = |W|` up to a factor `m` at these places (`IsUnitaryOfSize`). Let `τ (s +
1000)` bound `m` and the discriminant of `X.K`, and `τ.dim (s + 1000)` its degree. Then the Galois
image over some field of definition of `y`, of degree at most `τ (s + 10¹¹)`, preserves the lattices
`μ ^ (-ν) 𝒪ⁿ ∩ 𝔢` at all places (`IsParabolicDatum.latticeStabilizer`). -/
theorem exists_galoisImage_le_latticeStabilizer :
    ∃ k', T.DegreeHeightLE k' y (τ (s + 10 ^ 11)) ∧ T.galoisImage k' y ≤ Θ.latticeStabilizer μ := by
  -- The stabiliser is closed and has a small index. Extend `k` by this degree.
  obtain ⟨k', degree, le⟩ := (Λ.toHasCrudeDenominator.mono (by omega)).exists_galoisImage_le
    Θ.isClosed_latticeStabilizer (Θ.relIndex_latticeStabilizer_le hh modulus size small m_le W_le)
  exact ⟨k', degree.mono (τ.mono (by omega)), le⟩

end IsParabolicDatum

end AdaptedLift

end HermitianDatum.CongruenceTower

