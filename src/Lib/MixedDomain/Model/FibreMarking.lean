import Lib.Hermitian.Adele.Image
import Lib.MixedDomain.Reduction.WeaklySpecial
import Lib.MixedDomain.Theta.Coord
import Lib.Abelian.Galois.Conjugation
import Lib.Theta.Marking.BundlePoint
import Lib.Hermitian.Adele.Marking

/-!
# Galois conjugation on the fibres of a mixed Shimura variety

This file describes the Galois action on the fibres of a mixed Shimura variety. In a point
`p = (y, v, s)`, the period `y` determines an abelian variety, `v ∈ V_ℝ` a point of it, and
`s ∈ W_ℂ` a point of a torus bundle over it. Theta functions give projective coordinates on each
fibre. An automorphism `σ` of `ℂ` *carries* `p` to `q` if it maps the coordinates of `p` to a
multiple of those of `q`. A *marking* (`IsMarking`) is a symplectic similitude `g` over `ℤ̂` along
which `σ` carries the theta values at the torsion points over `y` to those over a second period
`y'`, up to one common factor, and which is `1` modulo `32` and commutes with the endomorphisms of
the datum. It plays the part of the action of `σ` on Tate modules.

The marking matches each abelian subvariety at `y` with one at `y'`
(`IsMarking.exists_isAdelicImage`), and `σ` carries the torsion points over the first to points
over the second (`IsMarking.exists_mem_coset_proportional_coord`).
`Lib.MixedDomain.Model.Tower` uses markings to define algebraic models.

Reference: Pink, *Arithmetical compactification of mixed Shimura varieties*, 1990; Mumford, *On the
equations defining abelian varieties I*, Invent. Math. 1, 1966.
-/

open Matrix FiniteAdele ProfiniteInt Module Set

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (M : PolarizedMixedDatum n α β)

/-! ### Markings and abelian subvarieties -/

/-- A rational subspace `B` of `V` defines an abelian subvariety of the fibre over `y` if and only
if its real span is stable under the complex structure of `τ y`, a nonzero multiple of `ρ(y)`. -/
theorem isAbelianSubspace_iff_stable {y B} (hy : y ∈ M.pure.domain) : M.IsAbelianSubspace y B ↔
    ∀ v ∈ B.realSpan, (M.τ y).complexStructure *ᵥ v ∈ B.realSpan := by
  simpa [M.complexStructure_eq hy, neg_mulVec, smul_mulVec] using
    ⟨fun hB => hB.mulVec_mem, fun stable => ⟨hy, stable⟩⟩

open Complex Real in
/-- At a torsion point `(y, b, c)` a unitary coordinate of kind `o` is the root of unity
`exp (2 π i χ_o c)` times the value of a theta function at the rational point `ε_o b`. -/
theorem unitaryCoord_torsionPoint (y b c i) : M.unitaryCoord (M.torsionPoint y b c) i =
    cexp (2 * π * I * character ℚ i.1 c) *
      (M.τ y).unitaryThetaVector 4 ((M.ε i.1).map (↑) *ᵥ (↑) ∘ b) i.2 :=
  congrArg (fun a => cexp (2 * π * I * a) * _) (map_character (Rat.castHom ℂ) ..).symm

/-- The matrix `g` over `ℤ̂` is a marking of the automorphism `σ` of `ℂ` from `y` to `y'`: it
describes how `σ` carries the torsion points of the abelian fibre over `y` to those over `y'`, and
it is compatible with the theta coordinates. It plays the part of the Galois action on Tate
modules. -/
structure IsMarking (σ : ℂ ≃+* ℂ) (y y' : Fin n → ℝ) (g : GL (α ⊕ α) ProfiniteInt) : Prop where
  /-- `g` is a symplectic similitude along which `σ` carries the values at the torsion points of
  some theta function over `y`, not zero at the origin, to those of a theta function over `y'`. -/
  isMarking : SiegelSpace.IsMarking σ (M.τ y) (M.τ y') g.1
  /-- `g` is the identity modulo `32`, so that it fixes the theta characteristics of level four. -/
  level : g.1.map (reduce (2 * 4 ^ 2)) = 1
  /-- `g` commutes with the endomorphisms of the datum. -/
  commute : ∀ o, Commute g.1 ((M.ε o).map (↑))

namespace IsMarking

variable {M} {σ : ℂ ≃+* ℂ} {y y' : Fin n → ℝ} {g : GL (α ⊕ α) ProfiniteInt}
  {B B' : Submodule ℚ (α ⊕ α → ℚ)} {L : Submodule ℚ (β → ℚ)} {p : M.Point}
  (h : M.IsMarking σ y y' g)
include h

/-- Let the marking carry the rational subspace `B` onto `B'`. As it is a similitude of the
polarisation, the orthogonal projections onto `B` and `B'` have the same denominator. -/
theorem den_orthogonalProj_eq (image : B.IsAdelicImage (g.map ofProfinite) B') :
    ((J α ℚ).orthogonalProj B').den = ((J α ℚ).orthogonalProj B).den := by
  -- The adelic matrix `a` of `g` is integral, and it intertwines the two projections.
  let a := (g.map ofProfinite).1
  let E := (J α ℚ).map ofRat
  have similitude : aᵀ * E * a = ofProfinite (cyclotomic σ) • E := by
    simpa [a, E] using! similitude_map ofProfinite h.isMarking.similitude
  exact (image.semiconjBy_orthogonalProj ((isUnit_cyclotomic σ).map _) similitude).den_eq
    (map_ofProfinite_mem_congruenceSubgroup_one g)

/-- Let the adelic matrix `g` of a marking carry the rational subspace `B` of `V` onto `B'`. Then
the brackets of vectors of `B'` lie in the span of the brackets of vectors of `B`. -/
theorem map₂_pairing_le_of_isAdelicImage (image : B.IsAdelicImage (g.map ofProfinite) B') :
    Submodule.map₂ (M.pairing ℚ) B' B' ≤ Submodule.map₂ (M.pairing ℚ) B B := by
  refine Submodule.map₂_le.2 fun v hv v' hv' => ?_
  -- Over the adeles the vectors of `B'` are images of vectors of `B`.
  let f := ofProfinite
  let G := g.1.map f
  have back {v} (hv : v ∈ B') : ∃ x ∈ B.adelicSpan, G *ᵥ x = ofRat ∘ v :=
    image.ge (Submodule.algebraMap_comp_mem_piBaseChange_iff.2 hv)
  obtain ⟨⟨x, hx, eq⟩, x', hx', eq'⟩ := And.intro (back hv) (back hv')
  -- The marking is a similitude of the bracket.
  have scaled : M.pairing _ (G *ᵥ x) (G *ᵥ x') = f (cyclotomic σ) • M.pairing _ x x' :=
    M.pairing_mulVec_of_commute x x' (similitude_map f h.isMarking.similitude)
      fun o => by simpa using! (h.commute o).map f.mapMatrix
  rw [← Submodule.algebraMap_comp_mem_piBaseChange_iff (L := FiniteAdele), M.comp_pairing, ← eq,
    ← eq', scaled]
  exact Submodule.smul_mem _ _ (pairing_mem_piBaseChange le_rfl hx hx')

open SiegelSpace

/-- If the rational subspace `B` of `V` defines an abelian subvariety of the fibre over `y`, and
`y'` lies in the domain, then the marking `g` carries `B` onto a rational subspace that defines one
of the fibre over `y'`. -/
theorem exists_isAdelicImage (hB : M.IsAbelianSubspace y B) (hy' : y' ∈ M.pure.domain) :
    ∃ B', B.IsAdelicImage (g.map ofProfinite) B' ∧ M.IsAbelianSubspace y' B' := by
  -- Write `B` as the kernel of an endomorphism `ψ`, and take the kernel of its conjugate `ψ'`.
  obtain ⟨ψ, hom, rfl⟩ := exists_isComplexTorusHom_ker_eq
    ((M.isAbelianSubspace_iff_stable hB.mem).1 hB)
  obtain ⟨ψ', hom', comm⟩ := h.isMarking.exists_isComplexTorusHom_conjugate h.isMarking hom
  refine ⟨_, Submodule.isAdelicImage_ker (φ' := ψ'.map (↑)) ?_,
    (M.isAbelianSubspace_iff_stable hy').2 fun v hv => ?_⟩
  · simpa [SemiconjBy, Function.comp_def] using congr($(comm).map ofProfinite)
  · -- The kernel of a complex linear map is a complex subspace.
    have kernel (w) : w ∈ (ψ'.map (↑)).mulVecLin.ker.realSpan ↔ ψ'.map (↑) *ᵥ w = 0 := by
      simp [Submodule.piBaseChange_ker, Function.comp_def]
    exact (kernel _).2 (hom'.mulVec_eq_zero ((kernel v).1 hv))

/-! ### Conjugate points -/

/-- **Conjugates of torsion points.** Let `g` be a marking (`IsMarking`): a symplectic similitude
along which the automorphism `σ` of `ℂ` carries the theta values at the torsion points over `y` to
those over `y'`, up to one common factor, and which is `1` modulo `32` and commutes with the
endomorphisms of the datum. Let it map the rational subspace `B ⊆ V` onto `B'`. Let `L ⊆ W` be a
rational subspace. Then `σ` takes the unitary theta coordinates of a torsion point `(y, b, c)` with
`b ∈ B` and `c ∈ L` to a nonzero multiple of those of a point of `B'_ℝ × L_ℂ` (`coset`) in the fibre
over `y'`. -/
theorem exists_mem_coset_proportional_coord (image : B.IsAdelicImage (g.map ofProfinite) B') {b c}
    (hb : b ∈ B) (hc : c ∈ L) :
    ∃ q ∈ M.coset B' L y', Proportional (σ ∘ M.unitaryCoord (M.torsionPoint y b c))
      (M.unitaryCoord q) := by
  -- Write `b = 4 z / d`, and choose an integral `z' ∈ B'` with `z' ≡ g z` modulo `2 d²`.
  obtain ⟨d, pos, z, z_eq⟩ := Submodule.exists_intCast_eq_nsmul ((4 : ℚ)⁻¹ • b)
  have : NeZero d := ⟨pos.ne'⟩
  obtain ⟨z', mem, congruent : MulVecModEq _ g.1 z z'⟩ :=
    image.exists_mulVecModEq (z_eq ▸ nsmul_mem (B.smul_mem _ hb) d) (2 * d ^ 2)
  let r (x : α ⊕ α → ℤ) : α ⊕ α → ℚ := (4 / d : ℚ) • (↑) ∘ x
  obtain rfl : b = r z := by simp [r, z_eq, funext_iff, field]
  -- At `(y, 4 x / d, c)` a coordinate is a root of unity times a value of the theta basis of level
  -- four at `ε_o x / d`.
  let e (a : ℚ) := Complex.exp (2 * Real.pi * .I * a)
  let U (y) (x : α ⊕ α → ℤ) (i : Option β × _) :=
    (M.τ y).thetaBasis 4 ((M.ε i.1).map (↑) *ᵥ fun j => (x j / d : ℝ)) i.2
  have coord (y x c i) :
      M.unitaryCoord (M.torsionPoint y (r x) c) i = e (character ℚ i.1 c) * U y x i := by
    have scale : Rat.cast ∘ r x = 4 • fun j => (x j / d : ℝ) := funext (by simp [r, field])
    rw [unitaryCoord_torsionPoint, scale, mulVec_smul]
    rfl
  -- The theta basis has as conjugates along `g` multiples by one `κ`, and `g` commutes with `ε_o`.
  obtain ⟨κ, κ_ne, basis⟩ :=
    h.isMarking.exists_isConjugateFunction_thetaBasis_of_reduce_eq_one (by decide) h.level
  have abelian (i) : σ (U y z i) = κ * U y' z' i := (basis i.2).comp (h.commute i.1) d congruent
  -- The roots of unity are raised to one power `t`.
  obtain ⟨t, toric⟩ :
      ∃ t : ℕ, ∀ o, σ (e (character ℚ o c)) = e (character ℚ o ((t : ℚ) • c)) := by
    simpa [e] using exists_map_exp_eq σ (character ℚ · c)
  -- So the image is `(y', 4 z' / d, t c)`.
  refine ⟨M.torsionPoint y' (r z') ((t : ℚ) • c),
    torsionPoint_mem_coset_iff.2 ⟨B'.smul_mem _ mem, L.smul_mem t hc⟩,
    .symm ⟨κ, κ_ne, funext fun i => ?_⟩⟩
  show σ (M.unitaryCoord _ i) = κ * M.unitaryCoord _ i
  rw [coord, coord, map_mul, toric, abelian, mul_left_comm]

end IsMarking

end PolarizedMixedDatum

