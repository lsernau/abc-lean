import Lib.Hermitian.Adele.Marking
import Lib.Hermitian.PeriodMap.Branch
import Lib.Hermitian.SliceConjugation.Graph
import Lib.Optimal.Special

/-!
# Irreducible sets whose Galois conjugates lie in a slice

This is the monodromy step in the proof that Galois conjugates of weakly special subvarieties are
weakly special. Let `X ⊆ 𝔤_ℝ` be a hermitian symmetric domain and `Γ` an arithmetic group whose
elements are congruent to `1` modulo `4`. A *tower* `T` is an algebraic model of `Γ \ X` with an
action of automorphisms `σ` of `ℂ` on its congruence covers. If `σ` sends `x` to `x'` in `Γ \ X` and
moves their level structures by `w ∈ Aut (𝔤 ⊗ 𝔸_f)`, we say that it *carries* `x` to `x'` with
*marking* `w`. The *slice* of a rational subalgebra `U` normalised by `y ∈ X` is the weakly special
subdomain `X ∩ (y + U_ℝ)`. A *branch* is an analytically irreducible set to which the theorem of the
fixed part applies.

Let `σ` fix the generator `ζ` of the field of definition and carry a branch `B` into the translates
of the slice of `U`. Then the marking of some point of `B` serves, modulo every integer, for all
points of `B` and the slice itself (`MapsNear`), and any other marking of a point of `B` serves for
a translate (`MapsNear.exists_isAdelicImage_mem_closure`). The main result is that some `u` that
serves in this way maps the least rational subspace whose real span contains `B - B` into `U`
(`exists_mapsNear_smul_le`). Indeed the congruence modulo `U` on its normaliser is a subalgebra `R`
of `𝔤 × 𝔤`. For `g` in the stabiliser of `B` in `Γ`, conjugated by `u`, the pairs `(g, 1)` move `R`
among finitely many subspaces, so they keep it by Minkowski's lemma. This is used in
`Lib.Hermitian.SliceConjugation.Slice`.

Reference: Orr 2021, Thm 5.2; Klingler, Otwinowska, Urbanik, On the fields of definition of Hodge
loci, 2023, Prop. 2.2 and 3.1.
-/

open Matrix Set Pointwise FiniteAdele

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : ℂ ≃+* ℂ} {g u : T.K}
  {x y z b : Fin n → ℝ} {U : Submodule ℚ (Fin n → ℚ)} {B S W : Set (Fin n → ℝ)}

/-! ### Conjugate subvarieties -/

/-- If `σ` carries `x` to `y`, their images in the model of `Γ \ X` (`baseModel`) are conjugate. -/
theorem Marking.isConjugate (marking : T.Marking σ x y u) :
    T.baseModel.toQuasiProjectiveModel.IsConjugate σ x y :=
  ⟨(T.mem_of_marking marking).1, (T.mem_of_marking marking).2, T.proportional_of_marking marking⟩

/-- If `σ` fixes the generator `ζ` of the field of definition, each point has a conjugate. -/
theorem exists_isConjugate (fixes : σ T.ζ = T.ζ) (x) (hx : x ∈ D.domain) :
    ∃ y, T.baseModel.toQuasiProjectiveModel.IsConjugate σ x y :=
  have ⟨y, _, marking⟩ := T.exists_marking σ fixes x hx
  ⟨y, marking.isConjugate⟩

/-- If `σ` fixes the generator `ζ` of the field of definition of the model of `Γ \ X`, the conjugate
under `σ` of a subvariety of this model is a subvariety of the same dimension. -/
theorem isSubvariety_conjugate (fixes : σ T.ζ = T.ζ)
    (hW : T.baseModel.toQuasiProjectiveModel.IsSubvariety W) :
    T.baseModel.toQuasiProjectiveModel.IsSubvariety
      (T.baseModel.toQuasiProjectiveModel.conjugate σ W) ∧
      T.baseModel.toQuasiProjectiveModel.dim (T.baseModel.toQuasiProjectiveModel.conjugate σ W) =
        T.baseModel.toQuasiProjectiveModel.dim W :=
  hW.conjugate (exists_isConjugate fixes) (exists_isConjugate (σ.symm_apply_eq.2 fixes.symm))

/-! ### Points that are carried into a slice by markings near a given one -/

variable (T σ u z S) in
/-- The automorphism `σ` carries `z` into `S` with markings arbitrarily near `u`, that is, congruent
to `u` modulo any given integer. In this sense one `u` can serve as the marking of many points. -/
def MapsNear : Prop := u ∈ closure {v | ∃ p ∈ S, T.Marking σ z p v}

variable (hU : D.IsNormalisedSubalgebra U y)
include hU

/-- **Change of marking.** Let `σ` carry `z` into the slice `S = X ∩ (y + U_ℝ)`, moving its level
structures by matrices arbitrarily near `u` (`MapsNear`). Let it carry `z` to `x`, moving them by
`g u`. Then `g` maps `U ⊗ 𝔸_f` onto `V ⊗ 𝔸_f` for a rational subalgebra `V` normalised by `x`, and
it is a limit of elements `γ` of `Γ` with `γ U = V` and `γ S = X ∩ (x + V_ℝ)`. -/
theorem MapsNear.exists_isAdelicImage_mem_closure (near : T.MapsNear σ u z (D.slice U y))
    (marking : T.Marking σ z x (g * u)) :
    ∃ V, D.IsNormalisedSubalgebra V x ∧ U.IsAdelicImage g.1 V ∧ g ∈ closure
      (T.markingOfΓ '' {γ | γ.1 • U = V ∧ γ.1 • D.slice U y = D.slice V x}) := by
  -- If `v` is a marking of `z` into `S`, then `γ = g u v⁻¹` has `x ∈ γ S`. So `x` normalises `γ U`,
  -- which leaves a finite set `𝒱` of subalgebras.
  let A (V) := T.markingOfΓ '' {γ | γ.1 • U = V ∧ γ.1 • D.slice U y = D.slice V x}
  let 𝒱 := {V | D.IsNormalisedSubalgebra V x ∧ D.den V = D.den U}
  have finite : 𝒱.Finite :=
    finite_setOf_isNormalisedSubalgebra_den_eq (T.mem_of_marking marking).2 _
  have maps : MapsTo (g * u * ·⁻¹) {v | ∃ p ∈ D.slice U y, T.Marking σ z p v} (⋃ V ∈ 𝒱, A V) := by
    rintro v ⟨p, hp, at_z⟩
    obtain ⟨γ, rfl, eq : g * u = T.markingOfΓ γ * v⟩ := exists_eq_act_of_marking at_z marking
    have mem : γ.1 • U ∈ 𝒱 :=
      ⟨(hU.of_mem_slice hp).smul γ.1, (isMorphism_of_mem_aut γ.1.2).den_smul⟩
    exact mem_biUnion mem
      ⟨γ, ⟨rfl, by rw [slice_smul, slice_eq_of_mem hp]⟩, by simp [eq]⟩
  -- Let `v` tend to `u`. The closure of a finite union is the union of the closures.
  obtain ⟨V, ⟨hV, -⟩, limit⟩ : ∃ V ∈ 𝒱, g ∈ closure (A V) := by
    simpa [finite.closure_biUnion] using maps.closure (by fun_prop) near
  -- The members of `A V` carry `U` onto `V`. This is an equation for the projections, so `g` does
  -- too.
  have closed : IsClosed {k : T.K | U.IsAdelicImage k.1 V} := by
    simp only [isAdelicImage_iff_semiconjBy hU hV]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  refine ⟨V, hV, closed.closure_subset_iff.2 ?_ limit, limit⟩
  rintro _ ⟨γ, ⟨rfl, -⟩, rfl⟩
  exact isAdelicImage_markingOfΓ γ

/-- **Passage to pairs.** Let `σ` carry `z` into `S = X ∩ (y + U_ℝ)`, moving its level structures by
`u` modulo any integer (`MapsNear`), and let it carry `b` to `y`, moving them by `u`. For a rational
subspace `V` let `R` consist of the pairs `(a, a')` with `a - a' ∈ U` and `a' ∈ V`. In `X × X` it
then carries `(z, b)` into the slice of `R` through `(y, y)`, which contains `S × {y}`, moving the
level structures by `(u, u)` modulo any integer. So the change of marking applies to `R` if `R` is a
subalgebra normalised by `(y, y)`. -/
theorem MapsNear.prod_slice_pairAlgebra (near : T.MapsNear σ u z (D.slice U y))
    (marking : T.Marking σ b y u) (V) : (T.prod T).MapsNear σ (T.prodMarking T (u, u))
      (Fin.append z b) ((D.prod D).slice (pairAlgebra U V) (Fin.append y y)) := by
  -- Apply the continuous map `v ↦ (v, u)` to markings `v` that tend to `u`.
  have continuous : Continuous fun v ↦ T.prodMarking T (v, u) :=
    (T.continuous_prodMarking T).comp (by fun_prop)
  refine map_mem_closure (f := fun v ↦ T.prodMarking T (v, u)) continuous near
    fun v ⟨p, hp, at_z⟩ ↦ ?_
  -- If `v` is a marking from `z` to `p`, then `(v, u)` is one from `(z, b)` to `(p, y)`. This point
  -- lies in the slice: `(p, y) - (y, y) = (p - y, 0)` is in `R_ℝ`, as `p - y` is in `U_ℝ`.
  have mem : Fin.append p y - Fin.append y y ∈ (pairAlgebra U V).realSpan := by
    simpa [Fin.append_sub_append, append_mem_piBaseChange_pairAlgebra] using hp.2
  exact ⟨Fin.append p y, ⟨append_mem_domain_prod.2 ⟨hp.1, hU.mem⟩, mem⟩, marking_prod at_z marking⟩

/-- **The conjugated monodromy is trivial on `N(U) / U`.** Let `σ` carry `b ∈ B` to `y` with the
marking `u`, and each point of `B` into `X ∩ (y + U_ℝ)` with markings near `u` (`MapsNear`). If
`δ ∈ Γ` maps `B` onto itself, then `u δ u⁻¹ - 1` maps the normaliser of `U` into `U`, after
extension of scalars. This needs that the elements of `Γ` are congruent to `1` modulo `4`, as they
are in a tower. -/
theorem conj_mulVec_sub_mem (near : ∀ z ∈ B, T.MapsNear σ u z (D.slice U y)) (hb : b ∈ B)
    (marking : T.Marking σ b y u) {δ : T.Γ} (keeps : δ.1 • B = B) {a}
    (ha : a ∈ U.normalizer.adelicSpan) :
    (u * T.markingOfΓ δ * u⁻¹).1.1 *ᵥ a - a ∈ U.adelicSpan := by
  -- Put `g = u δ u⁻¹`. Then `g ^ k u = u δ ^ k` is a marking to `y` from the point `δ ^ (-k) b` of
  -- `B`.
  set g := u * T.markingOfΓ δ * u⁻¹
  let pair : T.K × T.K →* (T.prod T).K := T.prodMarking T
  have powers (k : ℕ) : ∃ c ∈ B, T.Marking σ c y (g ^ k * u) := by
    have keeps_pow : (δ ^ k)⁻¹.1 ∈ MulAction.stabilizer _ B := inv_mem (pow_mem keeps k)
    exact ⟨_, keeps_pow.le ⟨b, hb, rfl⟩,
      by simpa [g, conj_pow] using marking_act_left marking (δ ^ k)⁻¹⟩
  -- So the `(g, 1) ^ k` map the algebra `R` of pairs onto subalgebras normalised by `(y, y)`, and
  -- `(g, 1)` keeps `R`.
  let R := pairAlgebra U U.normalizer
  have hR : (D.prod D).IsNormalisedSubalgebra R (Fin.append y y) := hU.pairAlgebra
    (self_mem_slice hU.mem) Submodule.isSubalgebra_normalizer le_rfl hU.mem_realSpan_normalizer
  have fixed : R.IsAdelicImage (pair (g, 1)).1 R := by
    refine isAdelicImage_self_of_pow (y := Fin.append y y) fun k ↦ ?_
    obtain ⟨c, hc, at_c⟩ := powers k
    have at_pair : (T.prod T).Marking σ (Fin.append c b) (Fin.append y y)
        (pair (g, 1) ^ k * pair (u, u)) := by
      simpa [← map_pow, ← map_mul] using! marking_prod at_c marking
    obtain ⟨V, hV, image, -⟩ :=
      ((near c hc).prod_slice_pairAlgebra hU marking _).exists_isAdelicImage_mem_closure hR at_pair
    exact ⟨V, hV, image⟩
  -- Thus `(g a, a) ∈ R`.
  have image : directSum finSumFinEquiv (g.1.1, 1) *ᵥ Fin.append a a ∈ R.adelicSpan :=
    fixed.le ⟨_, append_mem_piBaseChange_pairAlgebra.2 ⟨by simp, ha⟩, rfl⟩
  rw [directSum_mulVec_append, append_mem_piBaseChange_pairAlgebra, one_mulVec] at image
  exact image.1

/-! ### Existence of the marking -/

variable (fixes : σ T.ζ = T.ζ)
  (subset : B ⊆ T.baseModel.toQuasiProjectiveModel.conjugate σ.symm
    (Zariski.orbit T.Γ (D.slice U y)))
include fixes subset

/-- **The action on level structures is constant on an irreducible set.** Let `σ ∈ Aut ℂ` fix the
generator `ζ` of the field of definition, and let it carry the image in `Γ \ X` of the analytically
irreducible set `B` into that of `S = X ∩ (y + U_ℝ)`. Then the marking `w ∈ Aut (𝔤 ⊗ 𝔸_f)`
(`Marking`, the action on level structures) from some point of `B` into `S` serves for all of `B`:
for each `N`, every point of `B` is carried into `S` with a marking congruent to `w` modulo `N`
(`MapsNear`). -/
theorem exists_mapsNear (hB : D.IsAnalyticallyIrreducible B) :
    ∃ c ∈ B, ∃ q ∈ D.slice U y, ∃ w, T.Marking σ c q w ∧
      ∀ z ∈ B, T.MapsNear σ w z (D.slice U y) := by
  -- On a model `Q N` of level `N` let `σ` act by `z ↦ p N z`: the coordinates of `p N z` are `σ` of
  -- holomorphic functions `f N` of `z`, and the markings `v N z` lie in one class `a N` modulo `N`.
  choose Q f a (le : ∀ N : ℕ+, (Q N).Γ ≤ T.Γ ⊓ D.congruenceSubgroup N) holomorphic partner using
    fun N : ℕ+ ↦ T.exists_model σ fixes N
  choose! p v (marking : ∀ N, ∀ z ∈ D.domain, T.Marking σ z (p N z) (v N z))
    (congr : ∀ N : ℕ+, ∀ z ∈ D.domain, v N z / a N ∈ T.K.level N)
    (same : ∀ N, ∀ z ∈ D.domain, Proportional (σ ∘ f N z) ((Q N).θ (p N z))) using partner
  -- So the preimages `A` of the orbits `W N γ` of the translates of `S` are analytic.
  let W (N) (γ : T.Γ) := Zariski.orbit (Q N).Γ (γ.1 • D.slice U y)
  have closed (N γ) : (Q N).toQuasiProjectiveModel.IsClosed (W N γ) := by
    simpa only [slice_smul] using (Q N).isClosed_orbit_slice (hU.smul γ.1)
  let A (i : ℕ+ × T.Γ) := p i.1 ⁻¹' W i.1 i.2
  have analytic (i) : D.periodDomain.IsAnalytic (A i) :=
    (closed i.1 i.2).isAnalytic_preimage (holomorphic i.1)
      (fun z hz ↦ (T.mem_of_marking (marking i.1 z hz)).2) (same i.1)
  -- Take a point `c` of `B` that is generic for these sets, and a marking `w` from it into `S`.
  obtain ⟨c, mem, generic : ∀ i, c ∈ A i → B ⊆ A i⟩ := hB.exists_generic analytic
  have hc : c ∈ D.domain := hB.subset_domain mem
  obtain ⟨q, hq, image⟩ : ∃ q ∈ D.slice U y, Proportional (σ ∘ T.θ c) (T.θ q) := by
    obtain ⟨_, ⟨γ, hγ, q, hq, rfl⟩, conjugate⟩ := subset mem
    exact ⟨q, hq, conjugate.symm.comp_coords.trans (T.proportional_act hγ hq.1).symm⟩
  obtain ⟨w, at_c : T.Marking σ c q w⟩ := exists_marking_of_proportional fixes hc hq.1 image
  refine ⟨c, mem, q, hq, w, at_c, fun z hz ↦ mem_closure_iff.2 fun N ↦ ?_⟩
  -- Write `p N c = γ q`. As `c` is generic, `p N z = δ γ x` lies in `W N γ` too.
  obtain ⟨γ, p_eq : p N c = γ.1 • q, v_eq : v N c = T.markingOfΓ γ * w⟩ :=
    exists_eq_act_of_marking at_c (marking N c hc)
  have c_mem : c ∈ A (N, γ) := Zariski.subset_orbit ⟨q, hq, p_eq.symm⟩
  obtain ⟨δ, hδ : δ ∈ (Q N).Γ, _, ⟨x, hx : x ∈ D.slice U y, rfl⟩,
      eq : δ • γ.1 • x = p N z⟩ := generic (N, γ) c_mem hz
  replace hz : z ∈ D.domain := hB.subset_domain hz
  -- Undo `γ` and the element `δ` of level `N`.
  lift δ to T.Γ using (le N hδ).1
  have back : T.Marking σ z x (T.markingOfΓ (δ * γ)⁻¹ * v N z) := by
    simpa [← eq, ← mul_smul] using marking_act_right (marking N z hz) (δ * γ)⁻¹
  -- Modulo `N` we have `δ ≡ 1` and `v N z ≡ v N c = γ w`, so this marking is `w`.
  have level : (T.markingOfΓ δ : T.K ⧸ T.K.level N) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (markingOfΓ_mem_level.2 (le N hδ).2)
  have constant : (v N z : T.K ⧸ T.K.level N) = v N c := QuotientGroup.eq_iff_div_mem.2 <| by
    simpa using div_mem (congr N z hz) (congr N c hc)
  have congruent : (w : T.K ⧸ T.K.level N) = ↑(T.markingOfΓ (δ * γ)⁻¹ * v N z) := by
    simp [level, constant, v_eq]
  exact ⟨_, ⟨x, hx, back⟩, congruent⟩

open Submodule in
/-- **The marking maps the directions along `B` into `U`.** Let `B` be a branch, such as an
irreducible component of the preimage of a subvariety, and let `rationalDirection B` be the least
rational subspace whose real span contains `B - B`. Let `σ ∈ Aut ℂ` fix the generator `ζ` of the
field of definition and carry the image of `B` in `Γ \ X` into that of `S = X ∩ (y + U_ℝ)`. Then
some `u ∈ Aut (𝔤 ⊗ 𝔸_f)`, by which `σ` moves the level structures of all points of `B` modulo any
integer (`MapsNear`), maps `rationalDirection B` into `U`, after extension of scalars to `𝔸_f`. -/
theorem exists_mapsNear_smul_le (branch : D.IsBranch T.Γ B) :
    ∃ u, (∀ z ∈ B, T.MapsNear σ u z (D.slice U y)) ∧
      u.1 • (rationalDirection B).adelicSpan ≤ U.adelicSpan := by
  -- Take a marking `u` from `b ∈ B` to `x ∈ S` that serves. Let `E` be the image under `u` of the
  -- direction of `B`, and `N` the normaliser of `U`.
  obtain ⟨b, hb, x, hx, u, marking, near⟩ := exists_mapsNear hU fixes subset branch.1
  refine ⟨u, near, ?_⟩
  rw [← slice_eq_of_mem hx] at near
  set E := u.1 • (rationalDirection B).adelicSpan
  let N := U.normalizer.adelicSpan
  -- If `u r ∈ N`, the module `u⁻¹ U` contains the `δ r - r` with `δ B = B`, so also `[a, r]` for
  -- `a` in the direction of `B`.
  have bracket : ⁅E, N⁆ ≤ U.adelicSpan := by
    refine lie_le_iff.2 ?_
    rintro _ ⟨a, ha, rfl⟩ r hr
    obtain ⟨r, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.1.isUnit r
    refine mem_of_eq_of_mem (u.2.1.mulVec_lie a r).symm <|
      branch.lie_mem (V := U.adelicSpan.comap u.1.1.mulVecLin) (fun δ ⟨hδ, keeps⟩ ↦ ?_) ha
    simpa [mul_assoc, mulVec_sub, -coe_units_inv] using!
      conj_mulVec_sub_mem (hU.of_mem_slice hx) near hb marking (δ := ⟨δ, hδ⟩) keeps hr
  -- As `U ≤ N`, the module `E` normalises `U`. It is semisimple, so is spanned by its brackets.
  have normal : E ≤ N := fun _ ha ↦ D.transporter_piBaseChange.le fun _ hr ↦
    lie_le_iff.1 bracket _ ha _ (piBaseChange_mono hU.le_normalizer hr)
  have perfect : ⁅E, E⁆ = E := by
    refine (u.2.1.bracket_map ..).trans (congrArg _ ?_)
    rw [D.bracket_piBaseChange, (branch.isSliceDirection hb).isSemisimpleSubalgebra.perfect]
  calc E = ⁅E, E⁆ := perfect.symm
    _ ≤ ⁅E, N⁆ := lie_mono le_rfl normal
    _ ≤ U.adelicSpan := bracket

end HermitianDatum.CongruenceTower
