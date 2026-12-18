import New.Shimura.GaloisOrbit.UniformizedModel.Division
import New.Shimura.GaloisOrbit.UniformizedModel.Covers
import New.Mixed.ThetaModel.Uniformized

/-!
# Level structures and level covers of a mixed Shimura variety

This folder is the mixed form of step 15 of the overview (Dichotomy). For a point `p` of small
degree, either its field is little ramified compared with its height, or `p` *descends*: a special
correspondence of bounded complexity lowers the dimension of its special closure (main theorem in
`Main`). The pure dichotomy holds on any quotient that has level covers and a lattice with a nearly
Hodge metric; this file, `InvariantMetric` and `LevelLattice` supply these. Much ramification then
gives a Galois degeneration, which `Family` and `DegenerationDescends` turn into a descent. After
`Main` read `Transcendental` (generic points descend).

This file builds the analogue of the covers `Y(M 2 ^ j) → Y(M)` of modular curves. A point of the
domain is `p = (y, v, s)`, with `y` in the pure domain `X`, `v` uniformising the abelian fibre and
`s` the toric fibre. Two points are *conjugate at level* `r` (`IsConjugateAtLevel`) if some `τ ∈ Aut
ℂ` respects the pure level `r` structures and matches the `r`-division points of all their
multiples. Main result (`ConstantsLE.hasLevelCovers`): for `r = 2 ^ j` there is a finite cover, of
degree polynomial in `r`, on which Galois conjugate points are conjugate at level `r`. The notion
sees the arithmetic group `Γ` modulo `r` (`map_adjointRep_eq_one_of_isConjugateAtLevel`). It
respects modulo `r` the
grading element `w` in Mumford–Tate algebras (`exists_weight_add_smul_mem`). The preimages of `w`
under isogenies span their parts in `ℚ w ⊕ V ⊕ W`, and the parts in `𝔢` are covered by the pure
theory.

## Glossary

For *slice*, *complexity*, *growth scale* and *descent* see `New.Mixed.Descent.Basic`, for *theta
tower* `New.Mixed.Descent.Arithmetic`. In a bound `σ (s + c)` the letter `s` is an index of the
scale, neither the toric coordinate nor a congruence level; `σ.dim s ≤ σ s` bounds exponents. The
letter `τ` stands for an automorphism of `ℂ`, while `M.τ y` is the period matrix at `y`.

* `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`: the Lie algebra of the datum, with grading element `w`, pure part `𝔢`, and
  the homology `V` and `W` of the abelian and toric fibres; the bracket `V × V → W` is `ψ`
  (`pairing`).
* *kind*: a block of theta coordinates. There is one, and one more for each coordinate of `W`. Each
  gives a point of the theta line bundle over the abelian fibre (`bundlePoint`).
* *Galois degeneration* (`HasGaloisDegeneration`): a degenerating family through `p` whose
  monodromy satisfies the linear equations of the Galois action on level structures at `p` and
  has a span with small generators; see `DegenerationDescends`.
-/

open SiegelSpace

noncomputable section

namespace PolarizedMixedDatum.ThetaTower

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {r : ℕ} {τ : ℂ ≃+* ℂ} {p p' : M.domain}

/-! ### Conjugation at a level, and level covers -/

variable (𝒯) in
/-- The map `(y, v, s) ↦ y` from the mixed model to the pure one. The first is a Segre product, so
in each chart the map is the projection to some of the affine coordinates, and covers of the pure
model pull back along it. -/
def toPureModel : 𝒯.uniformizedModel.Projection 𝒯.pureTower.toUniformizedModel where
  toFun p := ⟨p.1.y, p.2⟩
  chart := Prod.snd
  index i₀ i := (i₀.1, i)
  continuous := (continuous_subtype_val (p := (· ∈ M.domain))).fst.subtype_mk _
  map_ζ := id
  θ_ne_zero := right_ne_zero_of_mul
  ratio_eq ne _ := mul_div_mul_left _ _ (left_ne_zero_of_mul ne)
  isOffZeroLocus off := (inChart_and_isOffZeroLocus off).2

/-- The projection to the pure model is equivariant: `γ ∈ Γ` acts below by its matrix on `𝔢`. -/
theorem toPureModel_smul (γ : 𝒯.Γ) : 𝒯.toPureModel (γ • p) = γ.1.γ • 𝒯.toPureModel p := rfl

variable (𝒯) in
/-- The mixed Shimura variety carries a family of abelian varieties, pulled back from the pure
variety, and a tautological tuple of points of their theta line bundles (`bundlePoint`). Its theta
coordinates are among the coordinates of the model in each chart (`isMonomialIn`), the theta nulls
are monomials in these (`hasMonomialNulls`), and an automorphism of `ℂ` that matches two points
matches their abelian varieties (`exists_isMarking`). The field `τ` is the period matrix.
In this form `UniformizedModel.Division` gives the covers by division points. -/
def thetaBundleSection : 𝒯.uniformizedModel.ThetaBundleSection α (Option β) where
  τ p := M.τ p.1.y
  point p := M.bundlePoint p.1
  continuous_τ := continuous_induced_rng.2 <| continuous_matrix
    fun i j => (M.isHolomorphic_τ i j).continuousOn.comp_continuous (by fun_prop) (·.2)
  continuous_vector o := by
    unfold bundlePoint torusPoint
    fun_prop
  continuous_central o := by
    have := (character (β := β) ℂ o).continuous_of_finiteDimensional
    unfold bundlePoint
    fun_prop
  isMonomialIn := by
    simp only [bundleCoord_bundlePoint]
    have kinds : IsMonomialIn (kindSupports α β) Unit M.unitaryCoord Prod.fst M.thetaCoord :=
      fun A hA =>
      ⟨fun c _ => c, fun p => (M.proportional_unitaryCoord p).imp (by simp +contextual),
        by simpa [kindSupports] using hA⟩
    exact kinds.segreProduct_left Subtype.val _ 𝒯.pureTower.isBoundary.nonempty
  hasMonomialNulls := 𝒯.hasMonomialNulls.segreProduct_right _ _ nonempty_of_mem_kindSupports
  exists_isMarking {τ p p'} h := by
    obtain ⟨-, g, -, isMarking⟩ :=
      exists_marking_of_isConjugate h.map_ζ ⟨p.2, p'.2, h.proportional⟩
    exact ⟨g, isMarking.isMarking, isMarking.level⟩

variable (𝒯) in
/-- The points `p`, `p'` are *conjugate at level* `r` by the automorphism `τ` of `ℂ`: it carries `p`
to `p'` compatibly with level `r` structures. For elliptic curves with a basis of the `r`-torsion,
the analogue is that `τ` carries curve to curve and basis to basis. -/
structure IsConjugateAtLevel (r : ℕ) [NeZero r] (τ : ℂ ≃+* ℂ) (p p' : M.domain) : Prop where
  /-- `τ` matches the division points of order `r` of all multiples of the points of the theta line
  bundles that `p` and `p'` give. -/
  division : 𝒯.thetaBundleSection.KeepsDivisionPoints r τ p p'
  /-- `τ` keeps the pure level `r` structure. It carries the lattice `𝔢 ⊗ ℤ̂` at `y` to that at `y'`
  by some automorphism of `𝔢 ⊗ ℤ̂` (a marking), like the matrix in `GL₂(ℤ̂)` by which it matches the
  torsion points of two elliptic curves; this can be chosen as the identity modulo `r`. -/
  pure : 𝒯.pureTower.IsConjugateAtLevel r τ (𝒯.toPureModel p) (𝒯.toPureModel p')

/-- **Effective congruence covers of the mixed variety.** For each `j` the variety has a finite
cover on which conjugate points are conjugate at level `2 ^ j` (`IsConjugateAtLevel`). Its degree is
at most `(2 · 2 ^ j) ^ e`, and the primes at which it may ramify divide an integer at most `2 ^ e`.
The exponent is effectively bounded in terms of the constants of `𝒯`: if these are at most `b`, then
`e = 40 (2 b + 1)² + b` will do. -/
theorem ConstantsLE.hasLevelCovers {b : ℕ} (bounded : 𝒯.ConstantsLE b) :
    𝒯.uniformizedModel.HasLevelCovers 𝒯.IsConjugateAtLevel (40 * (2 * b + 1) ^ 2 + b) := by
  -- Take the fibre products of the covers by division points and the pull-backs of the pure covers.
  -- The exponents add up.
  have budget : 40 * (Fintype.card α + Fintype.card (Option β)) ^ 2 ≤ 40 * (2 * b + 1) ^ 2 := by
    grw [Fintype.card_option, bounded.datum.genus_le, bounded.datum.card_β, two_mul, add_assoc]
  have division := 𝒯.thetaBundleSection.hasLevelCovers.mono budget
  have base := bounded.pure.hasLevelCovers.comap 𝒯.toPureModel
  exact (division.and base).imp fun _ _ _ _ _ _ ⟨keeps, level⟩ => ⟨keeps, level⟩

/-! ### What the level structures see

The multiples of `p` are `t p = (y, t v, t² s)`, and `q / r` means `r⁻¹ q`. The translations in `Γ`
are the `(4 l, m)` with `(l, m) ∈ V_ℤ × W_ℤ`; the factor `4` makes them periods of the theta
functions of level four. -/

variable [NeZero r]

/-- Let `τ` conjugate `p` to `p'` at level `r` (`IsConjugateAtLevel`). Let the isogeny `κ` multiply
points by `t ∈ ℕ`, `(y, v, s) ↦ (y, t v, t² s)`, and then apply the translation by `4 l` and `m`,
for integral vectors `l ∈ V_ℤ`, `m ∈ W_ℤ` (`intTranslation`). Then `τ` carries the image of the
division point `κ p / r` in projective space to that of `κ p' / r`. -/
theorem IsConjugateAtLevel.isConjugate_isogeny (h : 𝒯.IsConjugateAtLevel r τ p p') (t l m) :
    let κ := isogeny t (M.intTranslation l m)
    𝒯.model.IsConjugate τ ((κ p).dilate (r : ℝ)⁻¹) ((κ p').dilate (r : ℝ)⁻¹) := by
  -- The unitary coordinates of `κ q / r` are those of a division point in the theta line bundle.
  intro κ
  let c := M.bundlePeriod l m
  have y_eq (q) : (κ q).y = q.y := by simp [κ, isogeny_apply, intTranslation_smul, Point.translate]
  have same (q : M.Point) : Proportional
      ((M.τ q.y).bundleCoord (divisionPoint r c (multiple t (M.bundlePoint q))))
      (M.unitaryCoord ((κ q).dilate (r : ℝ)⁻¹)) := by
    -- The translation acts by the periods `c` and a common scalar `exp a`. After the division by
    -- `r` the coordinates differ by `exp (a / r²)`.
    obtain ⟨a, moved⟩ : ∃ a,
        M.bundlePoint (κ q) = commonScalar a * period c * multiple t (M.bundlePoint q) :=
      ⟨_, by rw [isogeny_apply, bundlePoint_intTranslation_smul, bundlePoint_dilate]⟩
    refine ⟨Complex.exp ((r : ℂ)⁻¹ ^ 2 * a), Complex.exp_ne_zero _, ?_⟩
    rw [← bundleCoord_bundlePoint, bundlePoint_dilate, moved]
    simp [y_eq, mul_assoc]
  -- The pure points below are conjugate, so only these coordinates are left to compare.
  obtain ⟨u, marking, -⟩ := h.pure
  rw [isConjugate_iff_of_marking (u := u) (by simpa [y_eq] using! marking)]
  exact ((same p).map τ).symm.trans ((h.division t c).trans (same p'))

/-- **Level structures determine `γ ∈ Γ` modulo `r`.** If each point `p` is conjugate to `γ p` at
level `r` under the identity of `ℂ`, then `γ` acts trivially modulo `r` on the integral Lie
algebra. -/
theorem map_adjointRep_eq_one_of_isConjugateAtLevel {γ : 𝒯.Γ}
    (h : ∀ p, 𝒯.IsConjugateAtLevel r (.refl ℂ) p (γ • p)) :
    (M.adjointRep ℤ γ).map ((↑) : ℤ → ZMod r) = 1 := by
  -- The pure part of `γ` is trivial.
  have pure : γ.1.γ.1.1.map ((↑) : ℤ → ZMod r) = 1 :=
    𝒯.pureTower.adjointHodgeVariation.map_eq_one (g := ⟨_, γ_mem_pure γ.2⟩) fun y => by
      simpa only [toPureModel_smul] using! (h ⟨.mk y 0 0, y.2⟩).pure
  -- Let `o` be an origin. The matrix of `γ` on `V` is a marking of the identity from `o` to `γ o`,
  -- of level `32`. So it is trivial too.
  let o : M.domain := ⟨.mk M.pure.base 0 0, M.pure.base_mem_domain⟩
  have marking : SiegelSpace.IsMarking 1 (M.τ o.1.y) (M.τ (γ.1 • o.1).y) (γ.1.g.1.map (↑)) :=
    γ.1.τ_smul o.2 ▸ isMarking_one_smul ..
  have level : (γ.1.g.1.map (↑)).map (ProfiniteInt.reduce (2 * 4 ^ 2)) = 1 := by
    simpa [Function.comp_def] using (map_γ_eq_one_and_map_g_eq_one γ.2 𝒯.dvd_level).2
  have abelian : γ.1.g.1.map ((↑) : ℤ → ZMod r) = 1 := by
    simpa [Function.comp_def] using (h o).division.map_reduce_eq_one marking level
  -- Some `a ∈ Γ` takes `o / r = o` to `γ o / r`. Let it translate by `(4 l, m)`.
  let D (x : M.Point) := x.dilate (r : ℝ)⁻¹
  have identity (x) : isogeny 1 (M.intTranslation 0 0) x = x := by
    ext1 <;> simp [isogeny_apply, intTranslation_smul, Point.translate]
  obtain ⟨mem, mem', same⟩ : 𝒯.model.IsConjugate (.refl ℂ) (D o) (D (γ.1 • o)) := by
    simpa only [identity] using! (h o).isConjugate_isogeny 1 0 0
  obtain ⟨a, -, eq : D (γ.1 • o) = a • D o⟩ := (proportional_iff mem mem').1 same
  -- Compare the fibre coordinates: `γ` translates by `(4 r l, r² m)`, and `r l`, `r² m` vanish
  -- modulo `r`.
  have v_eq (i) : (r : ℝ)⁻¹ * (4 * γ.1.l i) = 4 * a.l i := by simpa [D, o] using congr(($eq).v i)
  have s_eq (k) : (r ^ 2 : ℂ)⁻¹ * γ.1.m k = a.m k := by simpa [D, o] using congr(($eq).s k)
  have hl : γ.1.l = r • a.l := funext fun i => Int.cast_injective (α := ℝ) <| by
    simpa [field, NeZero.ne] using v_eq i
  have hm : γ.1.m = r ^ 2 • a.m := funext fun k => Int.cast_injective (α := ℂ) <| by
    simpa [field, NeZero.ne] using s_eq k
  exact map_adjointRep_eq_one hl hm pure abelian

/-- **Galois conjugation respects the grading element modulo `r`.** Divide the points `q` and `q'`
by `r` in their fibres, `(y, v, s) ↦ (y, v / r, s / r²)`, and let the results be conjugate in the
model under an automorphism `τ` of `ℂ` that fixes its field of definition `ℚ(ζ)`. If the
Mumford–Tate algebra of `q` contains the grading element `w = .mk 1 0 0 0` (the weight), then that
of `q'` contains `w + r e` for some integral vector `e`. For the torus `𝔾ₘ = ℂ / ℤ` take the toric
coordinates `0` for `q` and `s` for `q'`. The image `exp (2 π i s / r²)` of the divided point is
conjugate to `1`, so equal to `1`; thus `s ∈ r² ℤ`, and the vector is `w - 2 s`. -/
theorem exists_weight_add_smul_mem (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ) {q q' : M.Point}
    (h : 𝒯.model.IsConjugate τ (q.dilate (r : ℝ)⁻¹) (q'.dilate (r : ℝ)⁻¹))
    (mem : .mk 1 0 0 0 ∈ mumfordTateAlgebra q) :
    ∃ e : M.LieAlg ℤ, (↑) ∘ (.mk 1 0 0 0 + r • e) ∈ mumfordTateAlgebra q' := by
  -- Multiplication `ρ` by `r` takes `D x = x / r` back to `x`, and so their algebras.
  let D (x : M.Point) := x.dilate (r : ℝ)⁻¹
  let ρ := M.isogeny r 1
  have image (x) : (mumfordTateAlgebra (D x)).map ρ.lie = mumfordTateAlgebra x := by
    have back : ρ (D x) = x := by ext1 <;> simp [ρ, D, isogeny_apply, NeZero.ne]
    rw [← Hom.mumfordTateAlgebra_apply, back]
  -- It is injective on `P` and fixes `w`. So the algebra of `D q` contains `w`, and the least
  -- special subdomain through `D q` contains the origin `0 (D q)` of the fibre.
  have weight : .mk 1 0 0 0 ∈ mumfordTateAlgebra (D q) := by
    have fixes : ρ.lie (.mk 1 0 0 0) = .mk 1 0 0 0 := by
      simp [ρ, Hom.lie_apply, map_matrix_isogeny, dilation_mulVec]
    exact (bijective_lie_isogeny 1 r).1.mem_set_image.1 ((image q).ge (fixes.symm ▸ mem))
  have origin : (D q).dilate (0 : ℕ) ∈ specialSubdomain (mumfordTateAlgebra (D q)) := by
    refine mem_specialSubdomain_of_deligneGrading_mem
      (mem_specialSubdomain_mumfordTateAlgebra h.left_mem) ?_
    -- The grading at an origin is `w`.
    suffices LieAlg.mk 1 0 0 0 ∈ (mumfordTateAlgebra (D q)).complexSpan by simpa
    simpa using (Submodule.algebraMap_comp_mem_piBaseChange_iff (L := ℂ)).2 weight
  -- Conjugation keeps origins and special closures, the orbits under `Γ` of these subdomains.
  have closure : (D q').dilate (0 : ℕ) ∈ specialClosure 𝒯.Γ (D q') :=
    (conjugate_specialClosure fix h).le ⟨_, Zariski.subset_orbit origin, isConjugate_dilate fix h 0⟩
  -- So some `a ∈ Γ` takes a point `x` of the least special subdomain through `D q'` to the origin.
  -- The fibre coordinates of `x` are the translation part `(4 l, m)` of `a⁻¹`.
  obtain ⟨a, -, x, hx : x ∈ specialSubdomain (mumfordTateAlgebra (D q')), eq : a • x = _⟩ := closure
  have x_eq : x = .mk x.y ((4 : ℝ) • (↑) ∘ a⁻¹.l) ((↑) ∘ a⁻¹.m) := by
    ext1 <;> simp [eq_inv_smul_iff.2 eq]
  -- Multiply by `r`. The grading at `ρ x` is `w - 4 r l - 2 r² m`.
  have multiple : ρ x ∈ specialSubdomain (mumfordTateAlgebra q') :=
    image q' ▸ ρ.mapsTo_specialSubdomain hx
  let e : M.LieAlg ℤ := .mk 0 0 (-4 • a⁻¹.l) (-2 • r • a⁻¹.m)
  have grading : (ρ x).deligneGrading = ((↑) : ℚ → ℂ) ∘ (↑) ∘ (.mk 1 0 0 0 + r • e) := by
    rw [x_eq]
    ext <;> simp [ρ, e, isogeny_apply, sq, mul_assoc, mul_left_comm, -nsmul_eq_mul]
  exact ⟨e, Submodule.algebraMap_comp_mem_piBaseChange_iff.1
    (Set.mem_of_eq_of_mem grading.symm (deligneGrading_mem_complexSpan multiple))⟩

end PolarizedMixedDatum.ThetaTower
