import Lib.Hermitian.SpecialPoint.TorusAtPoint
import Lib.Lie.Root.RegularGrading
import Lib.Hermitian.Model.GaloisLie

/-!
# Galois acts by inner automorphisms

The period bound studies the Galois action at a point `y` of a Shimura variety on single ideals of
the complexified derived Mumford–Tate algebra, so it needs to know that Galois does not permute
them. This file shows that the action is even inner. Here `X ⊆ 𝔤_ℝ` is a hermitian domain and `T` a
tower of models of the congruence covers of `Γ \ X`. `T.Marking φ x x' w` says that the automorphism
`φ` of `ℂ` takes the image of `x` to that of `x'` and moves level structures by `w`, its *marking*.
It lies in `T.K`, the group of integral automorphisms of `𝔤 ⊗ 𝔸_f` that are `1` modulo the level.

Main result (`Marking.actionAt_mem_innerGroup`): a marking from `y` to itself is inner, at every
place, on each semisimple rational subalgebra `V` that `y` normalises. An automorphism of `V` that
is `l`-adically near `1` is inner; this settles `l = 2`, as `4` divides the level. For other `l`,
move `y` in its *slice* `X ∩ (y + V_ℝ)` to a point fixed by a rational Cartan subalgebra of `V`. On
this subalgebra a marking acts by one rational map at all primes, so it is inner at `l` as at `2`.
-/

open Matrix Set
open scoped Matrix.Norms.Elementwise

namespace HermitianDatum

open LieLattice

variable {n l : ℕ} [Fact l.Prime] {D : HermitianDatum n} {T : D.CongruenceTower} {y : Fin n → ℝ}
    {φ : ℂ ≃+* ℂ}
  {u : T.K} {V : Submodule ℚ (Fin n → ℚ)} (marking : T.Marking φ y y u)
  (hV : D.IsNormalisedSubalgebra V y) (semisimple : D.IsSemisimpleSubalgebra V)

namespace CongruenceTower.Marking

include marking hV

/-- **Markings are nearly constant along a slice.** Let `φ` fix the image of `y` in `Γ \ X` and act
on its level structures by `u`. Let `y` normalise the rational subalgebra `V`, and let `x` lie in
the slice `X ∩ (y + V_ℝ)`. Then `φ` takes `x` to some `x'` and moves its level structures by `c u`,
where `c` is `1` modulo a given `N` and maps `V` onto itself. -/
theorem exists_marking_near {x} (hx : x ∈ D.slice V y) (N : ℕ+) :
    ∃ x', ∃ c ∈ T.K.level N, V.IsAdelicImage c.1 V ∧ T.Marking φ x x' (c * u) := by
  -- The slice is carried into itself. Let `g u` be a marking of `x`.
  have near : T.MapsNear φ u x (D.slice V y) :=
    marking.mapsNear hV (marking.isAdelicImage_self hV) hx
  obtain ⟨p, w, at_x⟩ := T.exists_marking φ (T.map_ζ_of_marking marking) x hx.1
  obtain ⟨g, rfl⟩ : ∃ g, g * u = w := mul_right_surjective u w
  -- Then `g` maps `V` onto some `V'`, and it is a limit of elements of `Γ` that do the same.
  obtain ⟨V', -, by_g : V.IsAdelicImage g.1 V', limit⟩ :=
    near.exists_isAdelicImage_mem_closure hV at_x
  obtain ⟨γ, by_γ, level⟩ : ∃ γ, V.IsAdelicImage (T.markingOfΓ γ).1 V' ∧
      (T.markingOfΓ γ)⁻¹ * g ∈ T.K.level N := by
    obtain ⟨_, ⟨γ, ⟨rfl, -⟩, rfl⟩, congr⟩ := mem_closure_iff.1 limit N
    exact ⟨γ, isAdelicImage_markingOfΓ γ, QuotientGroup.eq.1 congr.symm⟩
  -- Take `c = γ⁻¹ g`. As `g u` is a marking from `x` to `p`, `c u` is one from `x` to `γ⁻¹ p`.
  refine ⟨γ⁻¹.1 • p, (T.markingOfΓ γ)⁻¹ * g, level, by_g.trans by_γ.symm, ?_⟩
  simpa only [mul_assoc, map_inv] using marking_act_right at_x γ⁻¹

/-- **Markings are inner.** Let the automorphism `φ` of `ℂ` fix the image of `y` and act on level
structures by `u` (`marking`). Let `V` be a semisimple rational subalgebra with `[y, V_ℝ] ⊆ V_ℝ`
(`semisimple`, `hV`). A place `v` over a prime `l` makes the `l`-component of `u` a complex matrix
`v.actionAt u`. This matrix agrees on `V_ℂ` with a product of exponentials of nilpotent elements
of `V_ℂ`, which is what membership in `innerGroup` says. -/
theorem actionAt_mem_innerGroup (v : PadicPlace l) :
    v.actionAt u ∈ semisimple.piBaseChange.innerGroup := by
  -- This holds for the elements of level `l ^ 2` that preserve `V`.
  let G : Subgroup (GL (Fin n) ℂ) := semisimple.piBaseChange.innerGroup
  have near {l} [Fact l.Prime] (v : PadicPlace l) {w : T.K} (keeps : V.IsAdelicImage w.1 V)
      (level : w ∈ T.K.level (l ^ 2)) : v.actionAt w ∈ G :=
    D.isKilling.map_mem_innerGroup_of_norm_lt (g := T.padic l w) (padic_mem_autGroup w)
      (norm_padic_sub_one_lt level) v.ofPadic _ fun _ ↦ keeps.actionAt_mulVec_mem v
  -- So it suffices to treat a marking `w = c u` at a point `x` that a maximal torus `Z` fixes.
  obtain ⟨x, hx, Z, torus : D.IsTorusAt Z x, maximal⟩ := hV.exists_mem_slice_isTorusAt
  obtain ⟨x', c, level, keeps_c, at_x⟩ := marking.exists_marking_near hV hx ⟨l ^ 2, NeZero.pos _⟩
  rw [← G.mul_mem_cancel_left (near v keeps_c level), ← map_mul]
  set w := c * u
  have keeps : V.IsAdelicImage w.1 V := (marking.isAdelicImage_self hV).trans keeps_c
  -- On `Z` it is one rational map at `v` and at `2`.
  let v₂ := PadicPlace.chosen 2
  have agree (a) (ha : a ∈ Z.complexSpan) : (v.actionAt w).1 *ᵥ a = (v₂.actionAt w).1 *ᵥ a :=
    at_x.map_mulVec_eq (v.ofPadic.comp (FiniteAdele.component l))
      (v₂.ofPadic.comp (FiniteAdele.component 2))
      (Submodule.piBaseChange_mono torus.le_stabilizer ha)
  -- At `2` it is inner, by its level: it agrees on `V_ℂ` with an elementary `e`. So at `v` it
  -- agrees with `e` on `Z_ℂ`, a Cartan subalgebra of `V_ℂ`.
  obtain ⟨e, he, agrees⟩ : v₂.actionAt w ∈ G := near v₂ keeps (mem_level_two_sq w)
  refine semisimple.piBaseChange.mem_innerGroup_of_eqOn_cartan (actionAt_mem_autGroup v w)
    (fun _ ↦ keeps.actionAt_mulVec_mem v) maximal.piBaseChange
    (D.elementaryGroup_mono semisimple.piBaseChange.ad_mem he) fun a ha ↦ ?_
  rw [agree a ha, agrees a (maximal.piBaseChange.le ha)]

omit hV in
/-- At every place, a marking from `y` to itself acts on `𝔤_ℂ` as a product of exponentials of
nilpotent elements. These products form `elementaryGroup ⊤`; this is the case `V = 𝔤`. -/
theorem actionAt_mem_elementaryGroup (v : PadicPlace l) : v.actionAt u ∈ D.elementaryGroup ⊤ :=
  LieLattice.IsSemisimpleSubalgebra.innerGroup_le_of_eq_top _ Submodule.piBaseChange_top <|
    marking.actionAt_mem_innerGroup (isNormalisedSubalgebra_top (T.mem_of_marking marking).1)
      D.isKilling.isSemisimpleSubalgebra_top v

end CongruenceTower.Marking

end HermitianDatum
