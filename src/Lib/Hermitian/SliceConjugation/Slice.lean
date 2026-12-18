import Lib.Hermitian.Slice.Transport

/-!
# Galois conjugates of weakly special subvarieties

Let `T` be a tower of level structures over a model of `Γ\X` defined over `ℚ(ζ)`. This file shows
that an automorphism `σ` of `ℂ` that has a marking, and so fixes `ζ`, takes a weakly special
subvariety into (classically, onto) a weakly special subvariety whose algebra is adelically
conjugate to its own. The slice `D.slice U y` is the weakly special subdomain `X ∩ (y + U_ℝ)`, for a
rational subalgebra `U` normalised by `y`; its direction is the least rational subspace whose real
span contains the differences of its points. A marking `u` from `y` to `y'` is an automorphism of
`𝔤 ⊗ 𝔸_f` that records how `σ`, which takes `y` to `y'`, moves the level structures.

The marking identifies the direction of a slice through `y` with a rational subalgebra `V`
normalised by `y'`, and `σ` takes the slice into that of `V` (`exists_isAdelicImage_slice`). The
proof compares the monodromy of the subvariety with that of its conjugate. `Marking.sliceDim_le`
compares the dimensions. The other files of this folder, except `Graph`, rest on these results.

Reference: Klingler, Otwinowska, Urbanik, On the fields of definition of Hodge loci, 2023, Prop 3.1;
Orr, Galois conjugates of special points and special subvarieties in Shimura varieties, 2021, Thm
5.2.
-/

open Matrix Pointwise Set Submodule

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : ℂ ≃+* ℂ} {y y' : Fin n → ℝ}
  {u : T.K} {U V : Submodule ℚ (Fin n → ℚ)}

/-- **A conjugate of a weakly special subdomain lies in the slice of the adelic image.** Let
`σ ∈ Aut ℂ` take `y` to `y'` with the marking `u`, and let `U` be the direction of its slice
`S = X ∩ (y + U_ℝ)` (`IsSliceDirection`). Then `u (U ⊗ 𝔸_f) = V ⊗ 𝔸_f` for a rational subalgebra `V`
normalised by `y'`, and `σ` takes each point of `S` into `X ∩ (y' + V_ℝ)`, with markings congruent
to `u` modulo any given integer (`MapsNear`). -/
theorem exists_isAdelicImage_slice (marking : T.Marking σ y y' u) (hU : D.IsSliceDirection U y) :
    ∃ V, D.IsNormalisedSubalgebra V y' ∧ U.IsAdelicImage u.1 V ∧
      ∀ z ∈ D.slice U y, T.MapsNear σ u z (D.slice V y') := by
  -- Take a dense branch `B`, with direction `U'`, of the conjugate `W` of the orbit of the slice
  -- `S`.
  set S := D.slice U y
  let W := T.baseModel.toQuasiProjectiveModel.conjugate σ (Zariski.orbit T.Γ S)
  have fixes := T.map_ζ_of_marking marking
  have fixes' := T.map_ζ_of_marking (T.marking_symm marking)
  have hW : T.baseModel.toQuasiProjectiveModel.IsSubvariety W :=
    (isSubvariety_conjugate fixes (T.baseModel.isSubvariety_orbit_slice hU.1)).1
  obtain ⟨B, inside, branch, ⟨b, hb⟩, dense⟩ :=
    Model.exists_isBranch hW (isNormalisedSubalgebra_top hU.mem) fun _ hz ↦
      Zariski.subset_orbit ⟨hW.isClosed.subset hz, by simp⟩
  let U' := rationalDirection B
  have hU' : D.IsNormalisedSubalgebra U' b := (branch.isSliceDirection hb).1
  -- As `σ⁻¹` takes `B` into the translates of `S`, some marking maps `U'` into `U`.
  obtain ⟨w', -, back : w'.1 • U'.adelicSpan ≤ U.adelicSpan⟩ :=
    exists_mapsNear_smul_le hU.1 fixes' (inside.trans inter_subset_left) branch
  -- Conversely `σ` takes `S` into the translates of the slice of `U'`, and `S` is a branch of its
  -- orbit. So some marking `w` maps `U` into `U'`, hence onto it.
  have receives :
      S ⊆ T.baseModel.toQuasiProjectiveModel.conjugate σ.symm
        (Zariski.orbit T.Γ (D.slice U' b)) := by
    intro z hz
    obtain ⟨p, conjugate⟩ := exists_isConjugate fixes z hz.1
    have mem : p ∈ W := ⟨z, Zariski.subset_orbit hz, conjugate⟩
    exact ⟨p, branch.subset_orbit_slice hb dense mem, conjugate.symm⟩
  obtain ⟨w, near : ∀ z ∈ S, T.MapsNear σ w z (D.slice U' b),
      forth : w.1 • (rationalDirection S).adelicSpan ≤ U'.adelicSpan⟩ :=
    exists_mapsNear_smul_le hU' fixes receives (T.baseModel.isBranch_slice hU)
  rw [hU.rationalDirection_eq] at forth
  have onto : U.IsAdelicImage w.1 U' := smul_eq_of_smul_le forth back
  -- Write `u = g w`. Then `g` maps `U'` onto a translate `V`.
  obtain ⟨g, rfl⟩ : ∃ g, u = g * w := ⟨u * w⁻¹, by simp⟩
  obtain ⟨V, hV, image : U'.IsAdelicImage g.1 V, limit⟩ :=
    (near y (self_mem_slice hU.mem)).exists_isAdelicImage_mem_closure hU' marking
  refine ⟨V, hV, onto.trans image, fun z hz ↦ ?_⟩
  -- If `γ` near `g` takes the slice of `U'` to that of `V`, and `v` near `w` is a marking into the
  -- first, then `γ v` is one into the second.
  refine map_mem_closure₂ continuous_mul limit (near z hz) ?_
  rintro _ ⟨γ, ⟨-, moves⟩, rfl⟩ v ⟨p, hp, at_z : T.Marking σ z p v⟩
  exact ⟨γ • p, moves.le ⟨p, hp, rfl⟩, marking_act_right at_z γ⟩

variable (marking : T.Marking σ y y' u) (hU : D.IsNormalisedSubalgebra U y)
  (image : U.IsAdelicImage u.1 V)
include marking hU image

/-- Let `σ` take `y` to `y'` and move the level structures by the marking `u`, and let `u` map `U`
onto `V`. Then `σ` takes each point of the weakly special subdomain `D.slice U y` into
`D.slice V y'`, with markings congruent to `u` modulo any given integer. -/
theorem Marking.mapsNear {z} (hz : z ∈ D.slice U y) : T.MapsNear σ u z (D.slice V y') := by
  -- This holds for the image `U'` of the direction of the slice, which lies in `V`.
  obtain ⟨U', -, direction, near : ∀ z ∈ _, T.MapsNear σ u z (D.slice U' y')⟩ :=
    exists_isAdelicImage_slice marking hU.isSliceDirection
  rw [slice_rationalDirection_slice hU.mem] at near
  have le : U' ≤ V := direction.mono image (rationalDirection_le_of_subset_slice subset_rfl)
  refine closure_mono ?_ (near z hz)
  exact fun v ⟨z', hz', conjugate⟩ ↦ ⟨z', slice_mono le hz', conjugate⟩

/-- If a marking from `y` to `y'` maps a subalgebra `U` normalised by `y` onto a subalgebra `V`
normalised by `y'`, then the dimension of the slice of `U` is at most that of the slice of `V`. -/
theorem Marking.sliceDim_le (hV : D.IsNormalisedSubalgebra V y') :
    D.sliceDim U ≤ D.sliceDim V := by
  -- The orbit of the first slice lies in the conjugate under `σ⁻¹` of the orbit `W` of the second.
  let W := Zariski.orbit T.Γ (D.slice V y')
  let W' := T.baseModel.toQuasiProjectiveModel.conjugate σ.symm W
  have subset : Zariski.orbit T.Γ (D.slice U y) ⊆ W' := by
    rintro _ ⟨γ, hγ, x, hx, rfl⟩
    obtain ⟨v, x', hx', at_x : T.Marking σ x x' v⟩ :=
      closure_nonempty_iff.1 ⟨u, marking.mapsNear hU image hx⟩
    exact ⟨x', Zariski.subset_orbit hx', (marking_act_left at_x ⟨γ, hγ⟩).isConjugate.symm⟩
  calc D.sliceDim U ≤ T.baseModel.toQuasiProjectiveModel.dim W' :=
      (T.baseModel.dim_orbit_slice hU).ge.trans
        (T.baseModel.toQuasiProjectiveModel.isNoetherian.dim_mono subset)
    _ = T.baseModel.toQuasiProjectiveModel.dim W :=
      (isSubvariety_conjugate (T.map_ζ_of_marking (T.marking_symm marking))
        (T.baseModel.isSubvariety_orbit_slice hV)).2
    _ = D.sliceDim V := T.baseModel.dim_orbit_slice hV

end HermitianDatum.CongruenceTower
