import Lib.LinearAlgebra.Small.Span
import Lib.Theta.LineBundle.Chow
import Lib.Theta.Torus.Product

/-!
# Conjugation of all points of a torus

This file extends the action of an automorphism `σ` of `ℂ` from the torsion points of a principally
polarised torus to all its points. Let `u` be a marking of `σ` from `τ` to `τ'` (`IsMarking`): a
matrix over `ℤ̂` that gives this action on torsion points. Theta functions `f`, `f'` are conjugate
if `σ (f x) = f' (u x)` at torsion points. An ample family is a finite family of sections of one
ample line bundle without common zero; it maps the torus to projective space. A point `x'` is a
conjugate of `x` (`IsConjugatePoint`) if `σ` carries the image of `x` to the image of `x'`, for all
pairs of conjugate ample families. The type of a theta function is the Chern class of its line
bundle; `E = -J` is the principal polarisation.

Torsion points are dense and the image of a torus is a projective variety, by Chow's theorem. So
conjugate ample families have conjugate images. As the theta coordinates separate points, it is
enough to test one pair: the theta coordinates on `τ` and an ample family on `τ'` conjugate to them
(`isConjugatePoint_iff_of_isConjugateFunction`). Hence every point has a conjugate, unique modulo
the lattice, and conjugation is an isomorphism of groups (`IsMarking.exists_addEquiv`) that commutes
with homomorphisms (`IsConjugatePoint.mulVec`). `Lib.Abelian.Galois.Conjugation` uses this to
conjugate homomorphisms of tori.
-/

open Matrix ProfiniteInt Heisenberg NumberField

namespace SiegelSpace

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : SiegelSpace ι} {u u' : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}
  {x x' x'' y y' : ι ⊕ ι → ℝ} {τ₁ τ₁' : SiegelSpace ι'}
  {u₁ : Matrix (ι' ⊕ ι') (ι' ⊕ ι') ProfiniteInt} {φ φ' : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℤ}
  {M N : ℕ} [NeZero M] [NeZero N]

variable (σ τ τ' u x x') in
/-- The point `x'` of the torus of `τ'` is the conjugate under the automorphism `σ` of the point `x`
of the torus of `τ`: if ample families `h` on `τ` and `h'` on `τ'` satisfy `σ (h y) = h' (u y)` at
torsion points `y`, then `σ (h x)` is a nonzero multiple of `h' x'`. So `σ` carries the image of
`x` in projective space to the image of `x'`. In applications `u` is a marking (`IsMarking`), the
matrix over the profinite integers by which `σ` maps the torsion points of `τ` to those of `τ'`. -/
def IsConjugatePoint : Prop :=
  ∀ ⦃β : Type⦄ [Fintype β] ⦃F F' χ χ'⦄ ⦃h h' : (ι ⊕ ι → ℝ) → β → ℂ⦄,
    IsAmpleFamily τ.complexStructure F h χ → IsAmpleFamily τ'.complexStructure F' h' χ' →
      (∀ i, IsConjugateFunction σ u (h · i) (h' · i)) → Proportional (h' x') (σ ∘ h x)

/-- If `σ` carries the value at `x` of each continuous function to the value at `x'` of each
continuous conjugate, then `x'` is a conjugate of `x`. -/
theorem isConjugatePoint_of_forall_map_eq (values : ∀ f f', Continuous f → Continuous f' →
    IsConjugateFunction σ u f f' → σ (f x) = f' x') : IsConjugatePoint σ τ τ' u x x' := by
  -- The members of ample families are continuous, so the factor of proportionality is `1`.
  intro β _ F F' χ χ' h h' ample ample' conj
  have value (i) : σ (h x i) = h' x' i :=
    values _ _ (ample.mem i).1.continuous (ample'.mem i).1.continuous (conj i)
  exact ⟨1, one_ne_zero, funext fun i => by simp [value]⟩

/-! ### From torsion points to all points -/

variable (τ) in
/-- The projective coordinates form an ample family of type `16 E`. -/
theorem isAmpleFamily_thetaBasis_four :
    IsAmpleFamily τ.complexStructure (4 ^ 2 • -J ι ℤ) (τ.thetaBasis 4) :=
  τ.isAmpleFamily_thetaBasis (by decide)

/-- Let `4 ∣ M`, and let `σ` carry the theta values of level `M` at the point `y` of the torus of
`τ` to a nonzero multiple of the vector `v`. Then `σ` carries those at `x` to a nonzero multiple of
`v` if and only if `x - y` is a period, that is an integer vector. -/
theorem proportional_iff_sub_mem_intVectors (hM : 4 ∣ M) {v : ThetaChar ι M → ℂ}
    (hy : Proportional v (σ ∘ τ.thetaBasis M y)) :
    Proportional v (σ ∘ τ.thetaBasis M x) ↔ x - y ∈ intVectors _ := by
  rw [← proportional_thetaBasis_iff hM]
  exact ⟨fun hx => by simpa [Function.comp_def] using (hy.symm.trans hx).map σ.symm,
    fun same => hy.trans (same.map σ)⟩

open MvPolynomial (zeroLocus vanishingIdeal) in
/-- **Conjugate ample families have conjugate images.** Let `σ (h y) = h' (u y)` at torsion points
`y`, for ample families `h`, `h'` on two tori and an invertible matrix `u` over `ℤ̂`. Then for each
point `x'` there is a point `x` such that `σ (h x)` is a multiple of `h' x'`. -/
theorem _root_.Heisenberg.IsAmpleFamily.exists_proportional_of_isConjugateFunction {β : Type}
    [Fintype β] {j j' F F' χ χ'} {h h' : (ι ⊕ ι → ℝ) → β → ℂ} (hh : IsAmpleFamily j F h χ)
    (hh' : IsAmpleFamily j' F' h' χ') (unit : IsUnit u)
    (conj : ∀ i, IsConjugateFunction σ u (h · i) (h' · i)) (x') :
    ∃ x, Proportional (h' x') (σ ∘ h x) := by
  -- Let `C` be the cone over the conjugate of `h`, and `Z` its Zariski closure.
  let C := coneOver (σ ∘ h ·) .univ
  let Z := zeroLocus ℂ (vanishingIdeal ℂ C)
  have closed : IsClosed (h' ⁻¹' Z) := (ComplexPoint.isClosed_zeroLocus _).preimage hh'.continuous
  -- At a torsion point `a' / d` the vector `h'` lies in `C`: take the point `a / d` with
  -- `u a ≡ a'`. These points are dense, so `h' x'` lies in `Z`.
  have limit : h' x' ∈ Z := closed.mem_of_forall_div_mem (x := x') fun d _ a' => by
    obtain ⟨a, congr⟩ := exists_mulVecModEq_of_isUnit unit (2 * d ^ 2) a'
    exact MvPolynomial.zeroLocus_vanishingIdeal_le C ⟨(a · / d), trivial,
      by simpa only [Function.comp_def, conj _ d congr] using! .rfl⟩
  -- The cone `C` is algebraic.
  exact hh.exists_proportional_of_mem_zeroLocus σ (hh'.ne_zero _) limit

/-- **One family of coordinates detects conjugate points.** Let `u` be an invertible matrix over
`ℤ̂`, and `U` the theta basis of `τ` of a level `M` with `4 ∣ M`. Let `σ (U y) = g' (u y)` at
torsion points `y`, for an ample family `g'` on `τ'`. Then `x'` is a conjugate of `x` if and only if
`σ (U x)` is a multiple of `g' x'`. -/
theorem isConjugatePoint_iff_of_isConjugateFunction (hM : 4 ∣ M) (unit : IsUnit u) {F' g'}
    (hg' : IsAmpleFamily τ'.complexStructure F' g')
    (coord : ∀ c, IsConjugateFunction σ u (τ.thetaBasis M · c) (g' · c)) :
    IsConjugatePoint σ τ τ' u x x' ↔ Proportional (g' x') (σ ∘ τ.thetaBasis M x) := by
  have hg : IsAmpleFamily _ _ (τ.thetaBasis M) := τ.isAmpleFamily_thetaBasis (by grind)
  refine ⟨fun hx => hx hg hg' coord, fun hx β _ F₁ F₁' χ χ' h h' hh hh' conj => ?_⟩
  -- Given conjugate families `h`, `h'`, take products. So some point `y` serves both families.
  have product := hg.segreProduct_comp hh (isComplexTorusHom_one _)
  have product' := hg'.segreProduct_comp hh' (isComplexTorusHom_one _)
  obtain ⟨y, both⟩ := product.exists_proportional_of_isConjugateFunction product' unit
    (fun i => (coord i.1).mul ((conj i.2).comp (by simp))) x'
  obtain ⟨hy, image⟩ :
      Proportional (g' x') (σ ∘ τ.thetaBasis M y) ∧ Proportional (h' x') (σ ∘ h y) := by
    simpa [comp_segreProduct, proportional_segreProduct_iff, hg'.ne_zero, hh'.ne_zero] using both
  -- The coordinates separate points, so `x - y` is a period.
  have period : x - y ∈ intVectors _ := (proportional_iff_sub_mem_intVectors hM hy).1 hx
  exact image.trans ((hh.proportional_of_sub_mem period).map σ)

/-- Let `σ` act on torsion points by the matrix `u`, and let `4 ∣ M`. There are theta functions `g'`
on `τ'` without common zero such that `σ (U y) = g' (u y)` at torsion points, for the theta basis
`U` of level `M` of `τ`. The point `x'` is a conjugate of `x` if and only if `σ (U x)` is a multiple
of `g' x'`. -/
theorem IsMarking.exists_isConjugatePoint_iff_proportional (hu : IsMarking σ τ τ' u) (hM : 4 ∣ M) :
    ∃ g', IsAmpleFamily τ'.complexStructure (M ^ 2 • -J ι ℤ) g' ∧
      (∀ c, IsConjugateFunction σ u (τ.thetaBasis M · c) (g' · c)) ∧
      ∀ x x', IsConjugatePoint σ τ τ' u x x' ↔ Proportional (g' x') (σ ∘ τ.thetaBasis M x) := by
  -- The marking permutes the coordinates, up to nonzero factors.
  have even : Even M := by grind
  obtain ⟨κ, κ_ne, n, π, onto, coord⟩ := hu.exists_isConjugateFunction_thetaBasis even
  let g' (x') (c) := κ * thetaRootOfUnity M ^ n c * τ'.thetaBasis M x' (π c)
  have ample : IsAmpleFamily _ _ g' :=
    (τ'.isAmpleFamily_thetaBasis even).mul_comp (by simp [κ_ne, thetaRootOfUnity]) onto
  exact ⟨g', ample, coord,
    fun x x' => isConjugatePoint_iff_of_isConjugateFunction hM hu.isUnit ample coord⟩

/-! ### Theta values at conjugate points -/

section Values

variable (hx : IsConjugatePoint σ τ τ' u x x')
include hx

/-- **The factor between theta values at conjugate points.** Let `x'` be a conjugate of `x`, and let
`σ (g x) = a g' x'` for conjugate ample families `g`, `g'` of types `F`, `F'`. Then
`σ (f x) = a ^ n f' x'` for all conjugate theta functions `f`, `f'` of types `n F`, `n F'`. All four
have the trivial semicharacter, so `f`, `f'` are sections of the `n`-th powers of the line bundles
of `g`, `g'`. -/
theorem IsConjugatePoint.map_eq_pow_mul {β : Type} [Fintype β] {F F'} {g g' : _ → β → ℂ}
    (hg : IsAmpleFamily τ.complexStructure F g) (hg' : IsAmpleFamily τ'.complexStructure F' g')
    (coord : ∀ c, IsConjugateFunction σ u (g · c) (g' · c)) {a : ℂ} (eq : σ ∘ g x = a • g' x')
    {n : ℕ} {f f'} (hf : f ∈ thetaFunctions τ.complexStructure (n • F))
    (hf' : f' ∈ thetaFunctions τ'.complexStructure (n • F'))
    (conj : IsConjugateFunction σ u f f') : σ (f x) = a ^ n * f' x' := by
  obtain rfl | n_ne := eq_or_ne n 0
  · -- Theta functions of type zero are constant.
    have constant {j F f} (hf : f ∈ thetaFunctions j (0 • F)) (y : ι ⊕ ι → ℝ) : f y = f 0 := by
      simpa using apply_smul_eq_of_nonpos hf (w := y) (by simp) 1
    rw [constant hf, constant hf', conj.apply_zero, pow_zero, one_mul]
  -- Join `f` to the `n`-th powers of the `g`, which have its type and no common zero. The joined
  -- families are conjugate, so proportional at `x` and `x'`.
  obtain ⟨b, -, same⟩ := hx ((hg.pow n_ne).sumElim fun _ : Unit => hf)
    ((hg'.pow n_ne).sumElim fun _ : Unit => hf') (Sum.rec (fun c => (coord c).pow n) fun _ => conj)
  -- The powers show that the common factor `b` is `a ^ n`.
  obtain ⟨c, c_ne⟩ := Function.ne_iff.1 (hg'.ne_zero x')
  have factor : σ (g x c ^ n) = b * g' x' c ^ n := congrFun same (.inl c)
  have value : σ (g x c) = a * g' x' c := congrFun eq c
  rw [map_pow, value, mul_pow, mul_left_inj' (pow_ne_zero _ c_ne)] at factor
  rw [factor]
  exact congrFun same (.inr ())

/-- **Theta values at the multiples of conjugate points.** Let `x'` be a conjugate of `x` along a
marking, and let `4 ∣ M`. There is a factor `a ≠ 0` such that `σ (f (t x)) = a ^ t² f' (t x')` for
all natural numbers `t` and all conjugate theta functions `f`, `f'` of type `M² E` with the trivial
semicharacter (`thetaSpace (M ^ 2)`). -/
theorem IsConjugatePoint.exists_map_nsmul_eq (hu : IsMarking σ τ τ' u) (hM : 4 ∣ M) :
    ∃ a ≠ 0, ∀ t : ℕ, ∀ f ∈ τ.thetaSpace (M ^ 2), ∀ f' ∈ τ'.thetaSpace (M ^ 2),
      IsConjugateFunction σ u f f' → σ (f (t • x)) = a ^ t ^ 2 * f' (t • x') := by
  -- Take the factor for the theta basis. The functions `f(t ·)` have the type `t² M² E`.
  obtain ⟨g', hg', coord, iff⟩ := hu.exists_isConjugatePoint_iff_proportional hM
  obtain ⟨a, a_ne, eq : σ ∘ τ.thetaBasis M x = a • g' x'⟩ := (iff ..).1 hx
  exact ⟨a, a_ne, fun t f hf f' hf' conj =>
    hx.map_eq_pow_mul (τ.isAmpleFamily_thetaBasis (by grind)) hg' coord eq
      (comp_nsmul_mem_thetaFunctions hf t) (comp_nsmul_mem_thetaFunctions hf' t)
      (conj.comp_nsmul t)⟩

end Values

/-! ### The group of conjugate points -/

/-- The origin is a conjugate of the origin. -/
theorem isConjugatePoint_zero : IsConjugatePoint σ τ τ' u 0 0 :=
  isConjugatePoint_of_forall_map_eq fun _ _ _ _ conj => conj.apply_zero

namespace IsConjugatePoint

variable (hu : IsMarking σ τ τ' u) (hx : IsConjugatePoint σ τ τ' u x x')
include hu hx

/-- **Conjugation of points commutes with homomorphisms.** Let `u` be a marking of `σ` at `τ`, and
let `u₁ φ = φ' u` for homomorphisms `φ` from the torus of `τ` to that of `τ₁` and `φ'` from the
torus of `τ'` to that of `τ₁'`. If `x'` is a conjugate of `x`, then `φ' x'` is a conjugate of
`φ x`. -/
theorem mulVec (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ)
    (hφ' : IsComplexTorusHom τ'.complexStructure τ₁'.complexStructure φ')
    (comm : u₁ * φ.map (Int.cast : ℤ → ProfiniteInt) = φ'.map (Int.cast : ℤ → ProfiniteInt) * u) :
    IsConjugatePoint σ τ₁ τ₁' u₁ (φ.map (↑) *ᵥ x) (φ'.map (↑) *ᵥ x') := by
  -- Pull conjugate families `h`, `h'` back. Their products with the coordinates and with the
  -- conjugates `g'` of these are ample.
  intro β _ F F' χ χ' h h' hh hh' conj
  obtain ⟨g', hg', coord, -⟩ := hu.exists_isConjugatePoint_iff_proportional dvd_rfl
  have graph : Proportional (segreProduct (g' x') (h' (φ'.map (↑) *ᵥ x')))
      (σ ∘ segreProduct (τ.thetaBasis 4 x) (h (φ.map (↑) *ᵥ x))) :=
    hx (τ.isAmpleFamily_thetaBasis_four.segreProduct_comp hh hφ) (hg'.segreProduct_comp hh' hφ')
      fun i => (coord i.1).mul ((conj i.2).comp comm)
  rw [comp_segreProduct, proportional_segreProduct_iff (hg'.ne_zero _) (hh'.ne_zero _)] at graph
  exact graph.2

omit hu in
/-- If `x'` is a conjugate of `x` under `σ` along `u`, and `u' u = 1`, then `x` is a conjugate of
`x'` under `σ⁻¹` along `u'`. -/
theorem symm (inverse : u' * u = 1) : IsConjugatePoint σ⁻¹ τ' τ u' x' x := by
  intro β _ F' F χ' χ h' h hh' hh conj
  have values : Proportional (h' x') (σ ∘ h x) := hx hh hh' fun i => (conj i).symm inverse
  simpa [Function.comp_def] using (values.map σ⁻¹).symm

omit hx in
/-- The point `x` is a conjugate of `x'` under `σ⁻¹`, along the inverse of a marking of `σ`, if and
only if `x'` is a conjugate of `x` under `σ`. -/
theorem _root_.SiegelSpace.IsMarking.isConjugatePoint_symm_iff :
    IsConjugatePoint σ⁻¹ τ' τ u⁻¹ x' x ↔ IsConjugatePoint σ τ τ' u x x' :=
  ⟨(·.symm hu.mul_inv), (·.symm hu.inv_mul)⟩

/-- Let `x'` be a conjugate of `x` under `σ`, along the marking `u`. Then it is a conjugate of `y`
too if and only if `y - x` is a period, that is an integer vector. -/
theorem iff_sub_mem_intVectors_left : IsConjugatePoint σ τ τ' u y x' ↔ y - x ∈ intVectors _ := by
  obtain ⟨g', -, -, iff⟩ := hu.exists_isConjugatePoint_iff_proportional dvd_rfl
  rw [iff] at hx ⊢
  exact proportional_iff_sub_mem_intVectors dvd_rfl hx

/-- **Uniqueness of the conjugate.** Let `x'` be a conjugate of `x` under `σ`, along the marking
`u`. Then `x''` is one too if and only if `x'' - x'` is a period. -/
theorem iff_sub_mem_intVectors : IsConjugatePoint σ τ τ' u x x'' ↔ x'' - x' ∈ intVectors _ := by
  rw [← hu.isConjugatePoint_symm_iff] at hx ⊢
  exact hx.iff_sub_mem_intVectors_left hu.symm

/-- If `x'` is a conjugate of `x` under `σ` and `x''` one of `x'` under `σ'`, then `x''` is a
conjugate of `x` under `σ' σ`. -/
theorem trans (hu' : IsMarking σ' τ' τ'' u') (hx' : IsConjugatePoint σ' τ' τ'' u' x' x'') :
    IsConjugatePoint (σ' * σ) τ τ'' (u' * u) x x'' := by
  -- The conjugate `g''` of the coordinates under `σ' σ` is a conjugate under `σ'` of their
  -- conjugate `g'` under `σ`.
  obtain ⟨g', hg', first, iff⟩ := hu.exists_isConjugatePoint_iff_proportional dvd_rfl
  obtain ⟨g'', hg'', both, iff'⟩ := (hu.trans hu').exists_isConjugatePoint_iff_proportional dvd_rfl
  have second (c) : IsConjugateFunction σ' u' (g' · c) (g'' · c) := by
    simpa [mul_assoc, hu.mul_inv] using ((first c).symm hu.mul_inv).trans (both c)
  rw [iff] at hx
  rw [iff']
  exact (hx' hg' hg'' second).trans (hx.map σ')

end IsConjugatePoint

namespace IsMarking

variable (hu : IsMarking σ τ τ' u)
include hu

/-- Along a marking, every point is a conjugate. -/
theorem exists_isConjugatePoint_left (x' : ι ⊕ ι → ℝ) : ∃ x, IsConjugatePoint σ τ τ' u x x' := by
  obtain ⟨g', hg', coord, iff⟩ := hu.exists_isConjugatePoint_iff_proportional dvd_rfl
  have ample := τ.isAmpleFamily_thetaBasis_four
  simpa only [iff] using ample.exists_proportional_of_isConjugateFunction hg' hu.isUnit coord x'

/-- Along a marking, every point has a conjugate. -/
theorem exists_isConjugatePoint (x : ι ⊕ ι → ℝ) : ∃ x', IsConjugatePoint σ τ τ' u x x' :=
  (hu.symm.exists_isConjugatePoint_left x).imp fun _ => hu.isConjugatePoint_symm_iff.1

/-- If `x'` and `y'` are conjugates of `x` and `y`, then `x' - y'` is a conjugate of `x - y`. -/
theorem _root_.SiegelSpace.IsConjugatePoint.sub (hx : IsConjugatePoint σ τ τ' u x x')
    (hy : IsConjugatePoint σ τ τ' u y y') : IsConjugatePoint σ τ τ' u (x - y) (x' - y') := by
  -- Apply the two projections and their difference to a conjugate `(z, w)` of `(x, y)`.
  obtain ⟨q, both⟩ := (hu.prod hu).exists_isConjugatePoint (pair x y)
  obtain ⟨z, w, rfl⟩ := exists_eq_pair q
  have first : IsConjugatePoint σ τ τ' u x z := by
    simpa using
      both.mulVec (hu.prod hu) isComplexTorusHom_fst isComplexTorusHom_fst
        (mul_symplecticComap_inl ..)
  have second : IsConjugatePoint σ τ τ' u y w := by
    simpa using
      both.mulVec (hu.prod hu) isComplexTorusHom_snd isComplexTorusHom_snd
        (mul_symplecticComap_inr ..)
  have difference : IsConjugatePoint σ τ τ' u (x - y) (z - w) := by
    simpa [Matrix.map_sub, sub_mulVec] using both.mulVec (hu.prod hu)
      (isComplexTorusHom_fst.sub isComplexTorusHom_snd)
        (isComplexTorusHom_fst.sub isComplexTorusHom_snd)
      (by simp [Matrix.map_sub, Matrix.mul_sub, Matrix.sub_mul, ← mul_symplecticComap_inl,
        ← mul_symplecticComap_inr])
  -- The given conjugates differ from `z` and `w` by periods.
  rw [difference.iff_sub_mem_intVectors hu, sub_sub_sub_comm]
  exact sub_mem ((first.iff_sub_mem_intVectors hu).1 hx) ((second.iff_sub_mem_intVectors hu).1 hy)

/-- The point `a' / N` is a conjugate of `a / N` if and only if `u a ≡ a'` modulo `N`. -/
theorem isConjugatePoint_div_iff {a a' : ι ⊕ ι → ℤ} :
    IsConjugatePoint σ τ τ' u (a · / N) (a' · / N) ↔ MulVecModEq N u a a' := by
  -- One conjugate is `b / N`, for `b` close to `u a`, with the factor one. The others differ from
  -- it by periods.
  obtain ⟨b, congr⟩ := exists_mulVecModEq (2 * N ^ 2) u a
  have conj : IsConjugatePoint σ τ τ' u (a · / N) (b · / N) :=
    isConjugatePoint_of_forall_map_eq fun _ _ _ _ values => values N congr
  rw [conj.iff_sub_mem_intVectors hu, div_sub_div_mem_intVectors_iff, MulVecModEq,
    congr.of_dvd ⟨2 * N, by ring⟩]

alias ⟨_, isConjugatePoint_div⟩ := isConjugatePoint_div_iff

/-- **Conjugation is an isomorphism of groups.** Let `u` be a marking of `σ` from `τ` to `τ'`. There
is an additive bijection `s` from the torus of `τ` to the torus of `τ'` that takes the class of `x`
to the class of `x'` if and only if `x'` is a conjugate of `x` under `σ` (`IsConjugatePoint`). -/
theorem exists_addEquiv :
    ∃ s : (ι ⊕ ι → ℝ) ⧸ intVectors (ι ⊕ ι) ≃+ (ι ⊕ ι → ℝ) ⧸ intVectors (ι ⊕ ι),
      ∀ x x' : ι ⊕ ι → ℝ, s x = x' ↔ IsConjugatePoint σ τ τ' u x x' := by
  -- The class of a conjugate `f x` is additive in `x`.
  choose f conj using hu.exists_isConjugatePoint
  have eq_iff (x x' : ι ⊕ ι → ℝ) : (f x : _ ⧸ intVectors (ι ⊕ ι)) = x' ↔
      IsConjugatePoint σ τ τ' u x x' := by
    rw [(conj x).iff_sub_mem_intVectors hu, eq_comm, QuotientAddGroup.eq_iff_sub_mem]
  let s : (ι ⊕ ι → ℝ) →+ (ι ⊕ ι → ℝ) ⧸ intVectors _ :=
    .ofMapSub (f ·) fun x y => (eq_iff ..).2 ((conj x).sub hu (conj y))
  -- Every point is a conjugate, and only the periods have the conjugate `0`.
  have onto : Function.Surjective s := QuotientAddGroup.mk_surjective.forall.2 fun x' =>
    (hu.exists_isConjugatePoint_left x').imp fun x => (eq_iff x x').2
  have periods (x) : IsConjugatePoint σ τ τ' u x 0 ↔ x ∈ intVectors _ := by
    rw [isConjugatePoint_zero.iff_sub_mem_intVectors_left hu, sub_zero]
  exact ⟨QuotientAddGroup.liftEquiv _ onto
    (AddSubgroup.ext fun x => ((eq_iff x 0).trans (periods x)).symm), eq_iff⟩

/-- Let `4 ∣ M`. Along a marking `u ≡ 1` modulo `2 M²`, the point `x'` is a conjugate of `x` if and
only if `σ` carries the theta values of level `M` at `x` to a nonzero multiple of those at `x'`. For
the projective coordinates, `M = 4` and the modulus is `32`. -/
theorem isConjugatePoint_iff_proportional (hM : 4 ∣ M) (level : u.map (reduce (2 * M ^ 2)) = 1) :
    IsConjugatePoint σ τ τ' u x x' ↔ Proportional (τ'.thetaBasis M x') (σ ∘ τ.thetaBasis M x) := by
  -- Such a marking multiplies the theta basis by one factor `κ`.
  have even : Even M := by grind
  obtain ⟨κ, κ_ne, coord⟩ := hu.exists_isConjugateFunction_thetaBasis_of_reduce_eq_one even level
  have ample : IsAmpleFamily _ _ (κ • τ'.thetaBasis M ·) :=
    (τ'.isAmpleFamily_thetaBasis even).mul_comp (fun _ => κ_ne) Function.surjective_id
  have scaled : Proportional (τ'.thetaBasis M x') (κ • τ'.thetaBasis M x') := .smul .rfl κ_ne
  rw [isConjugatePoint_iff_of_isConjugateFunction hM hu.isUnit ample coord]
  exact ⟨scaled.trans, scaled.symm.trans⟩

end IsMarking

end SiegelSpace
