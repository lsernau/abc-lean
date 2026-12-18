import New.Period.Display.IsogenyClass

/-!
# Points over `𝔽_p` and their self-isogenies

The lifts of this folder get their torus from endomorphisms of a point modulo `p`. This file defines
these, the *self-isogenies*, and shows that a power of Frobenius is an isogeny; `RationalLift` makes
both into rational automorphisms of a lift. The model is an abelian variety over `𝔽_p`, and `𝔤` acts
as a Lie algebra of endomorphisms of its cohomology.

`R` holds the data of a large split prime `p` of good reduction (`DeRhamPrime`), `W` is the ring of
Witt vectors of the residue field, and `σ` its Frobenius (`frobeniusGL` on matrices). A point `P`
modulo `p` has a level structure away from `p` (a basis of the Tate modules), a *frame* (a basis of
the isocrystal, in which Frobenius is `b σ` with `b = P.matrix`), and a *lattice* (the Dieudonné
module). A pair `g : R.StructureGroup` changes the level structure and the frame. A point over `𝔽_p`
(`PrimeFieldPoint`) has a pair `φ = (γ, b⁻¹)`, the *descent datum*, with `φ • P.frobenius = P`. The
points of the domain that are split over `ℤ_p` reduce to such points
(`nonempty_primeFieldPoint`, used in `Display.HasReductionAt`). Main
result (`eventually_isIsogenous_pow_smul`): each isogenous point `Q` is isogenous to `φ ^ f • Q` for
some `f > 0`, because the orbit of its lattice under `σ` is finite.
-/

open Matrix MinusculeChevalleyLattice

/-! ### Notation

* `g.1` is the change of level structure, `g.1.1` its adelic matrix and `g.frame` the change of
  frame. The pair has the *lowest level* (`T.K`) if `g.1.1` is `1` modulo `T.M`.
* `P.frobenius` is the conjugate of `P` under `σ`, written in a frame in which it has the same `b`.
  It has the level structure of `P`, and the lattice of `b σ(h)` if `P` has that of `h`.
* *Isogenous* points have the same `b`, and a Hecke symmetry matches their level structures. The
  lattice may differ, and it determines the point in its isogeny class.
* `R.hodge` is the split Lie algebra of dimension `m`. Its automorphisms over `W[1/p]` form
  `autGroup`, with the identity component `G` (`identityComponent`), and `integralGroup` gives
  `G(W)`. A lattice is a coset of `GL(W)`, and a matrix `h` is read as its coset. -/

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime

variable {n m p : ℕ} [Fact p.Prime] {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical]
  {v : PadicPlace p} [T.GoodReduction v] {R : T.DeRhamPrime v m} {f : ℕ}
  {y : D.domain} {u : T.K} {P Q : R.PointModP} {g : R.StructureGroup} {h : GL (Fin m) v.WittField}

omit [T.IsCanonical] in
/-- A matrix of the lowest level is `1` modulo `4` at `2`, as `4` divides `T.M`. -/
theorem localPart_two_mem {a} (mem : a ∈ T.K) :
    FiniteAdele.localPart 2 a ∈ padicCongruenceSubgroup 2 (2 ^ 2) :=
  FiniteAdele.mem_congruenceSubgroup_iff_localPart.1 (mem_level_two_sq ⟨a, mem⟩) 2

namespace PointModP

/-- Let `Q` be isogenous to `P`, with the lattice spanned by `h`. If `g` fixes `P` and its frame
maps this lattice onto itself, then `g` fixes `Q`, because an isogenous point is determined by its
lattice. -/
theorem IsIsogenous.smul_eq (isogenous : P.IsIsogenous Q) (lattice : Q.lattice = h) (eq : g • P = P)
    (mem : h⁻¹ * g.frame * h ∈ v.wittIntegers.generalLinear (Fin m)) : g • Q = Q := by
  have isogenous_smul : P.IsIsogenous (g • Q) := by simpa only [eq] using isogenous.smul g
  have lattice_eq : Q.lattice = (g • Q).lattice := by
    simpa [lattice_smul, lattice, QuotientGroup.eq, mul_assoc] using mem
  exact isogenous.eq_of_lattice_eq isogenous_smul lattice_eq.symm

end PointModP

open PointModP

variable (R y u) in
/-- A *point over `𝔽_p`* below `y`: the reduction `P` of the point `y` of the domain, with standard
lattice and a descent datum `φ` that carries the Frobenius image of `P` back to `P` and acts on
level structures by the marking `u`. It imitates the reduction of an abelian variety at a prime of
degree one, with the action of Frobenius on its Tate modules and its Dieudonné module. -/
structure PrimeFieldPoint where
  /-- The underlying point modulo `p`. -/
  P : R.PointModP
  /-- The descent datum `φ = (γ, b⁻¹)`. The point `φ • P.frobenius` is the conjugate of `P` under
  `σ` with its level structure changed by `γ`; we write this map on points as `γ σ`. For an ordinary
  elliptic curve over `𝔽_p` let the Frobenius endomorphism `π` have the eigenvalues `α`, `p / α` in
  `ℤ_p`. Then `γ` and `b⁻¹` are conjugation by one of `π`, `π⁻¹` on the trace-zero endomorphisms of
  the Tate modules and of the isocrystal, with the eigenvalues `1` and `(α ^ 2 / p) ^ (± 1)` at `p`.
  -/
  descentDatum : R.StructureGroup
  /-- The lattice is the standard one, the coset of the identity matrix. -/
  lattice_eq : P.lattice = (1 : GL (Fin m) v.WittField)
  /-- The standard basis is a *Hodge frame*: the matrix `b` of the isocrystal lies in `G(W) μ(p)`,
  for the identity component `G` and the Hodge cocharacter `μ`. -/
  position : R.hodge.IsInPosition v.wittIntegers (IsUnit.natCast p).unit P.matrix R.hodge.μ
  /-- The change of frame in `φ` is `b⁻¹`. -/
  frame_eq : descentDatum.frame = P.matrix⁻¹
  /-- `φ` carries the Frobenius image back to the point. -/
  smul_frobenius : descentDatum • P.frobenius = P
  /-- `γ`, Frobenius on level structures prime to `p`, is the component of `u` away from `p`. -/
  away_eq : descentDatum.1 = FiniteAdele.away p u.1
  /-- The point `y` with the trivial level structure is a lift of `P`, with some filtration. -/
  hasLift : ∃ F, P.HasLift (.ofCone (y, 1)) 1 F

open WittVector renaming frobenius → σ in
/-- **The reduction of a split point.** Let the point `y` of the domain have coordinates in `ℤ_p`,
and let a matrix over `ℤ_p` identify the fibre of the de Rham bundle at `y` with the split Lie
algebra (`IsSplitAt`). Let the Frobenius element `φ` fix `y` and act on the level structures at `y`
through `u` (`Marking`). Then `y`, with the trivial level structure, reduces modulo `p` to a point
over `𝔽_p` (`PrimeFieldPoint`) on whose level structure Frobenius acts by the prime-to-`p` part of
`u`. -/
theorem nonempty_primeFieldPoint {φ} (hφ : v.IsFrobeniusPow 1 φ) (marking : T.Marking φ y y u)
    (split : T.IsSplitAt v R.hodge y) : Nonempty (R.PrimeFieldPoint y u) := by
  -- In a frame over `ℤ_p` the point `y` lies over `z`, which the marking `ψ` links to `σ(z)`.
  let ι := v.wittEmbedding
  obtain ⟨ψ, deck, -, adele_eq : ψ.adelicMatrix = u.1,
      multiple : (Point.ofCone (y, 1)).IsMarking φ ψ⟩ := marking.exists_isMultiple
  have away_eq : ψ.away p = FiniteAdele.away p u.1 := congrArg (FiniteAdele.away p) adele_eq
  obtain ⟨c, z, isStandardIn,
      conjugate : c.IsHeckeTranslateAt c ψ _ (z.map ι) ((z.map σ).map ι)⟩ :=
    exists_isHeckeTranslateAt_map_frobenius split hφ deck multiple
  have link : c.IsHeckeTranslate c ψ z (z.map σ) :=
    conjugate.isHeckeTranslate.of_map v.wittEmbedding_injective
  -- As `ψ` is integral at `p`, it links `z` to a frame at the point of `σ(z)` with the same
  -- crystal. Links are rigid, so this is the frame of `σ(z)`.
  have integral : ψ ∈ T.integralGroup p := deckGroup_le_integralGroup deck
  have joins : TranslatesTo ψ z.x (z.map σ).x :=
    translatesTo_of_isAbove v.wittEmbedding_injective conjugate.source conjugate.target
  obtain ⟨z', point, value, matrix_eq, standard⟩ :=
    Chart.exists_isValue_of_translatesTo (π := .id _) integral joins isStandardIn
  obtain rfl : z' = z.map σ :=
    value.isHeckeTranslate.eq_of_comp_eq link (congrArg ι.comp point)
  -- So `ψ` is an isogeny between the points `t` and `t'` with the standard lattice.
  let t : R.FramedWittPoint := { c, y := z, f := 1, a := 1, mem := one_mem _, isStandardIn }
  let t' : R.FramedWittPoint := ⟨c, z.map σ, 1, 1 * ψ.away p, one_mem _, standard⟩
  have isogeny : t.IsIsogenous t' ψ _ := ⟨integralGroup_le_isogenyGroup integral, rfl, matrix_eq,
    _, _, .refl, .refl, rfl, link.map v.ofWitt⟩
  -- The point `t'` is the image of `t` under Frobenius followed by `g = (γ, b⁻¹)`, where `γ` is the
  -- part of `ψ` away from `p` and `b σ` is the isocrystal of `t`.
  let b : R.hodge.autGroup _ :=
    ⟨t.matrix, by simpa [t, FramedWittPoint.frobenius] using t.frobenius.mem⟩
  let g : R.StructureGroup := (ψ.away p, b⁻¹)
  have image : g • t.frobenius = t' :=
    FramedWittPoint.ext rfl (heq_of_eq (inv_smul_smul t.matrix _))
      (show t.matrix⁻¹ * (t.matrix * v.frobeniusGL 1) = 1 by simp)
      (show ψ.away p * 1 = _ by simp [t'])
  let P : R.PointModP := ⟦t⟧
  have smul_frobenius : g • P.frobenius = P :=
    (congrArg (Quotient.mk _) image).trans (Quotient.sound ⟨⟨ψ⁻¹, _, isogeny.symm⟩, rfl⟩)
  exact ⟨{
    P, descentDatum := g, lattice_eq := rfl, frame_eq := rfl, smul_frobenius, away_eq
    position := by simpa [t] using! t.isHodgeFrame.mul_mem
    hasLift := ⟨_, t, z.map v.ofWitt, rfl, rfl, .refl, rfl, conjugate.source⟩ }⟩

namespace PrimeFieldPoint

variable (B : R.PrimeFieldPoint y u)

/-- Frobenius away from `p` has the lowest level. -/
theorem mem_K : B.descentDatum.1.1 ∈ T.K :=
  coe_mem_K_iff.2 (B.away_eq ▸ FiniteAdele.away_mem_congruenceSubgroup u.2.2)

/-- A *self-isogeny* of `B`: a change `g` of level structure and frame that fixes the point and
commutes with the descent datum, with two congruence conditions, at `p` and at `2`. It imitates the
action on Tate modules and Dieudonné module of a prime-to-`2 p` quasi-isogeny from an
abelian variety over `𝔽_p` to itself; a suitable power of such a map satisfies the congruences. It
becomes a rational automorphism at a suitable lift. The descent datum is no self-isogeny, since `b`
does not preserve the lattice. -/
structure IsSelfIsogeny (g : R.StructureGroup) : Prop where
  /-- It fixes the point. -/
  smul_eq : g • B.P = B.P
  /-- The frame is congruent to `1` modulo `p ^ 2`. So it also fixes the lattice of the isogenous
  point that is lifted. -/
  congr : v.abs.matrixNorm ((v.toComplexGL g.frame).1 - 1) ≤ v.abs p ^ 2
  /-- It commutes with the descent datum, so is defined over `𝔽_p`. -/
  commute : Commute g B.descentDatum
  /-- At `2` it is `1` modulo `4`. So it is an exponential at `2`, and its
  eigenvalues generate no root of unity but `1`: it is *neat* in the sense of Borel. So all its
  positive powers generate the same algebra. -/
  neat : FiniteAdele.localPart 2 g.1.1 ∈ padicCongruenceSubgroup 2 (2 ^ 2)

/-- If `g` fixes the point, its frame preserves the standard lattice: it is invertible over `W`. -/
theorem mem_generalLinear (eq : g • B.P = B.P) :
    g.frame ∈ v.wittIntegers.generalLinear (Fin m) := by
  simpa [eq, B.lattice_eq, QuotientGroup.eq] using lattice_smul (g := g) (P := B.P)

/-- The matrix `b` lies in the identity component of the automorphism group. -/
theorem matrix_mem_identityComponent : B.P.matrix ∈ R.hodge.identityComponent v.WittField :=
  B.position.mem_identityComponent

/-- The matrix `p b` has entries in `W`, as `μ` is minuscule. -/
theorem smul_matrix_mem_wittIntegers :
    (p : v.WittField) • B.P.matrix.1 ∈ v.wittIntegers.matrix := by
  simpa [-coe_units_inv] using mul_mem B.position.2.1
    ((R.hodge.smul_cocharacter_mem_iff v.irreducible_prime).2 R.hodge.mem_minuscule)

open scoped Norms.Elementwise in
variable (v) in
/-- A matrix over `ℚ_p` is integral over the Witt vectors if and only if its norm is at most `1`. -/
theorem map_ofPadic_mem_iff {z : Matrix (Fin m) (Fin m) ℚ_[p]} :
    z.map (WittVector.ofPadic p v.Residue) ∈ v.wittIntegers.matrix ↔ ‖z‖ ≤ 1 := by
  rw [norm_le_iff zero_le_one]
  exact forall₂_congr fun _ _ ↦ by
    simp [PadicPlace.wittIntegers, v.mem_ring_iff, ← v.abs_ofPadic, v.ofWittField_ofPadic]

open scoped Norms.Elementwise in
variable (v) in
/-- An invertible matrix over `ℚ_p` is invertible over the Witt vectors if and only if it and its
inverse have norm at most `1`. -/
theorem map_ofPadic_mem_generalLinear_iff {z : GL (Fin m) ℚ_[p]} :
    z.map (WittVector.ofPadic p v.Residue) ∈ v.wittIntegers.generalLinear (Fin m) ↔
      (padicAbs p).IsBoundedWithInverse 1 z := by
  have both : _ ↔ ‖z.1‖ ≤ 1 ∧ ‖z⁻¹.1‖ ≤ 1 :=
    and_congr (map_ofPadic_mem_iff v) (map_ofPadic_mem_iff v)
  simp only [← matrixNorm_padicAbs] at both
  exact both.trans ⟨fun le ↦ ⟨le.1, le.2⟩, fun le ↦ ⟨le.1, le.2⟩⟩

variable {B}

/-- If `g` commutes with the descent datum `(γ, b⁻¹)`, its frame commutes with `b`. -/
theorem commute_matrix (commute : Commute g B.descentDatum) : Commute g.frame B.P.matrix :=
  Commute.inv_right_iff.1 (B.frame_eq ▸ congr(($commute).frame))

/-- If `g` takes one isogenous point to another and commutes with the descent datum, then its frame
is an automorphism `j` over `ℚ_p`, read over the Witt vectors. -/
theorem exists_map_ofPadic_eq_frame (source : B.P.IsIsogenous P) (target : B.P.IsIsogenous Q)
    (eq : g • P = Q) (commute : Commute g B.descentDatum) :
    ∃ j ∈ R.hodge.autGroup ℚ_[p], j.map (WittVector.ofPadic p v.Residue) = g.frame := by
  -- Both points have the matrix `b`, which commutes with the frame. So `σ` fixes the frame.
  have matrix : Q.matrix = B.P.matrix := target.matrix_eq
  rw [← eq, matrix_smul, source.matrix_eq, (commute_matrix commute).eq, mul_assoc, mul_eq_left,
    mul_inv_eq_one] at matrix
  exact ChevalleyLattice.exists_map_ofPadic_eq g.2.prop matrix.symm

variable (B) in
/-- The matrix `b` is fixed by `σ`, so defined over `ℚ_p`. -/
theorem frobeniusGL_matrix : v.frobeniusGL B.P.matrix = B.P.matrix := by
  simpa [B.smul_frobenius, B.frame_eq, matrix_frobenius, eq_comm] using
    matrix_smul (g := B.descentDatum) (P := B.P.frobenius)

/-! ### Powers of the descent datum -/

variable (isogenous : B.P.IsIsogenous Q) (lattice : Q.lattice = h)
include isogenous lattice

/-- If `Q` is isogenous to the point, with lattice `h`, then so is its image `φ • Q.frobenius` under
`γ σ`, with lattice `σ h`. -/
theorem isIsogenous_smul_frobenius : B.P.IsIsogenous (B.descentDatum • Q.frobenius) ∧
    (B.descentDatum • Q.frobenius).lattice = v.frobeniusGL h := by
  have image : B.P.frobenius.IsIsogenous Q.frobenius := isogenous.frobenius.1.frobenius.1
  refine ⟨by simpa only [B.smul_frobenius] using image.smul B.descentDatum, ?_⟩
  simp [lattice_smul, lattice_frobenius lattice, isogenous.matrix_eq, B.frame_eq]

omit lattice in
/-- **Main result: a power of Frobenius is an isogeny.** Let `Q` be isogenous to the point `B.P`
over `𝔽_p`, and let `φ = (γ, b⁻¹)` be the descent datum of `B`. Then `Q` is isogenous to
`φ ^ k! • Q` for all large `k`. This is not automatic: `g • Q` is the same point with another level
structure and frame, and it is isogenous to `Q` only if an isogeny from the point to itself induces
the change `g`. For `φ ^ k!` this is a power of the Frobenius endomorphism, once `Q` is defined over
the field with `p ^ k!` elements. It moves the lattice, but it can be lifted together with a
self-isogeny. -/
theorem eventually_isIsogenous_pow_smul :
    ∀ᶠ k : ℕ in .atTop, Q.IsIsogenous (B.descentDatum ^ k.factorial • Q) := by
  -- Let `Q` have the lattice `h`. Its image `S` under `(γ σ) ^ i` has the lattice `σ ^ i (h)`, and
  -- is the image of `φ ^ i Q` under `(b σ) ^ i`.
  obtain ⟨h, lattice⟩ := QuotientGroup.mk_surjective Q.lattice
  have images (i : ℕ) : ∃ S, B.P.IsIsogenous S ∧ S.lattice = v.frobeniusGL^[i] h ∧
      S.IsIsogenous (B.descentDatum ^ i • Q) := by
    induction i with
    | zero => exact ⟨Q, isogenous, lattice.symm, by simpa using .refl⟩
    | succ i ih =>
      obtain ⟨S, source, lattice, power⟩ := ih
      obtain ⟨source', lattice'⟩ := isIsogenous_smul_frobenius source lattice
      have rotated : S.frobenius.IsIsogenous (B.descentDatum ^ i • Q) := power.frobenius.2
      exact ⟨B.descentDatum • S.frobenius, source', by rwa [Function.iterate_succ_apply'],
        by simpa only [pow_succ', mul_smul] using rotated.smul B.descentDatum⟩
  -- For large `k` the power `σ ^ k!` fixes the lattice, and then `S = Q`.
  filter_upwards [v.eventually_lattice_eq_frobeniusGL_iterate h] with k fixed
  obtain ⟨S, source, lattice', power⟩ := images k.factorial
  rwa [isogenous.eq_of_lattice_eq source (by rw [lattice', ← lattice, fixed])] at power

end PrimeFieldPoint

end HermitianDatum.CongruenceTower.DeRhamPrime

