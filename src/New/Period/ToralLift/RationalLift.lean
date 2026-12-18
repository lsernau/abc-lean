import Lib.Chevalley.Building.PadicGroup
import Lib.Hermitian.Automorphism.FixedVectors
import New.Period.Display.Transfer
import New.Period.ToralLift.CommonTorus

/-!
# Lifting a point modulo `p` along a torus

This file is the lifting step of the folder. Its model is Deuring's theorem: an elliptic curve over
a finite field lifts to characteristic zero together with a given endomorphism. As in Kisin's
construction of CM lifts, the point is first replaced by an isogenous one. `B` is a point over `𝔽_p`
at a large split prime of good reduction, with the isocrystal `b σ` over `W[1/p]`. Its *descent
datum* `φ` is the pair of Frobenius on level structures away from `p` and the change of frame `b⁻¹`,
and `η` is a self-isogeny (see `SelfIsogeny`). A *rational form* of such a pair `g` at a point `x`
of the domain is a rational automorphism of `𝔤` that fixes `x` and whose adelic and crystalline
realisations are the two components `g.1` and `g.frame` (`IsRationalForm`).

Main result (`IsSelfIsogeny.nonempty_rationalLift`, used in `SmallLift`): at some point `x` of the
domain `η` and some `φ ^ f` have rational forms `ε` and `δ`, and zeros of forms transfer from `x` to
the given lift `y` of `B` (`TransfersVanishing`), with some constant `b`. If the tower is
quasi-split with bounded data (`IsBoundedQuasiSplit`), `δ` is a polynomial in `ε` and `F ε`, `F ε⁻¹`
are integral (`IsHecke F ε`), then `b` is polynomial in `p`, `F` and the data. Idea: take a maximal
torus over `ℚ_p` through `b` and the frame of `η` (`CommonTorus`), and a lattice adapted to it. This
is the lattice of an isogenous point, and `x` is its lift with a Hodge filtration that the torus
fixes. The statement does not record this point.
-/

open Matrix MinusculeChevalleyLattice

/-! ### Adapted frames

A maximal torus `ϱ T ϱ⁻¹` is named by a complex matrix `ϱ`, for the standard torus `T`
of the split group `G`. The columns of a matrix `h` over `W[1/p]` span a lattice. The proof of
`IsSelfIsogeny.nonempty_rationalLift` takes from `Lib.Chevalley.Torus.TorusLattice` one that is
*adapted* to the torus (`IsTorusFrame.exists_adapted_isHodgeFrame`; the adapted lifts of
`Denominator` are another notion). This means four conditions.
1. `h⁻¹ b σ(h) ∈ G(W) μ(p)`, so the lattice is that of an isogenous point.
2. The torus fixes the filtration of a basis `f` of the lattice over the integers of `ℂ_p`. It is
   congruent to the Hodge filtration of `h` modulo a `(p - 2)`-th root of `p`, which is close enough
   for Grothendieck–Messing theory.
3. The points of the torus that are `1` modulo `p ^ 2` fix the lattice.
4. In the basis `f` some power of `b` is integral up to the Levi subgroup, the centraliser of `μ`.

For an ordinary elliptic curve `h` is a basis of eigenvectors of Frobenius. For a supersingular one
with `π ^ 2 = -p` the square of `b` is trivial. The torus fixes the eigenlines of `π`, which are
defined over `ℚ_p(√(-p))` and congruent to the Hodge line modulo `√(-p)` only. -/

namespace HermitianDatum.CongruenceTower.DeRhamPrime

open PointModP FramedWittPoint

variable {n m p : ℕ} [Fact p.Prime] {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical]
  {v : PadicPlace p} [T.GoodReduction v] {R : T.DeRhamPrime v m}
  {y : D.domain} {u : T.K} {B : R.PrimeFieldPoint y u} {η : R.StructureGroup}

/-- The change `g` of level structure and frame comes from a rational automorphism `δ` that fixes
the point `y` of the domain. Both components of `g` are conjugates of `δ`, by the level structure
`a` and by the matrix `E`, which maps the complex Lie algebra onto the split form of its
noncompact part. This says that the self-isogeny `g` lifts to characteristic zero at `y`. -/
structure StructureGroup.IsRationalForm (g : R.StructureGroup) (y : D.domain)
    (a : T.primeToPHeckeGroup p) (E : Matrix (Fin m) (Fin n) ℂ) (δ : D.rationalGroup) :
    Prop where
  /-- The map `δ` fixes `y`. -/
  ratAct_eq : δ.1 • y.1 = y
  /-- Away from `p`, the level structure `a` turns `δ` into the first component of `g`. -/
  away_eq : (Symmetry.hecke T δ).away p = a⁻¹ * g.1 * a
  /-- The matrix `E` is onto, so it can be cancelled on the right. -/
  injective : Function.Injective (· * E : Matrix (Fin m) (Fin m) ℂ → _)
  /-- It turns `δ` into the change of frame. -/
  gauge : (v.toComplexGL g.frame).1 * E = E * δ.1.1.map ((↑) : ℚ → ℂ)

/-- **A lift at which the isogenies that preserve a filtration are rational.** Let `h` be a basis of
the lattice of the point `Q` modulo `p`, adapted to its Hodge filtration (`IsHodgeFrame`). Let `f`
be a complex basis such that `f⁻¹ h` is an integral automorphism at `v` that preserves the standard
filtration modulo a `(p - 2)`-th root of `p` (`dividedPowerIdeal`, on which divided powers tend to
zero, as Grothendieck–Messing theory needs). Then `Q` lifts with the filtration of `f` to a point
`y` of the domain (not the `y` of the rest of the file) with a level structure `a ∈ T.K`, and there
is a map `E` from `𝔤 ⊗ ℂ` onto the isocrystal, as follows. Let the change `g` of level structure and
frame take `Q` to an isogenous point. Let the matrix of `g.frame⁻¹` in the basis `f`, times some
complex point `r` of the Levi subgroup of `μ`, be an integral automorphism that preserves the
standard filtration. Then `g` has a rational form `δ` (`IsRationalForm`): a rational automorphism
that fixes `y`, with `a δ a⁻¹ = g.1` away from `p` and `E δ = g.frame · E`. If `g` fixes `Q`, then
`δ` is integral and of base level at `p` (`integralGroup`). -/
theorem PointModP.exists_hasLift_isRationalForm {Q : R.PointModP} {h f}
    (frame : R.hodge.IsHodgeFrame v Q.matrix h) (lattice : Q.lattice = h)
    (close : f⁻¹ * v.toComplexGL h ∈ R.hodge.parahoric v.dividedPowerIdeal) :
    ∃ y a E, Q.HasLift (.ofCone (y, 1)) a f ∧ a.1 ∈ T.K ∧
      ∀ g : R.StructureGroup, Q.IsIsogenous (g • Q) → ∀ r ∈ R.hodge.levi ℂ R.hodge.μ,
        v.inFrame f g.frame⁻¹ * r ∈ (R.hodge.parabolic v.ring R.hodge.μ).mapRat →
        ∃ δ, g.IsRationalForm y a E δ ∧ (g • Q = Q → .hecke T δ ∈ T.integralGroup p) := by
  -- The filtration of `f` is congruent to the Hodge filtration of each representative `t` of `Q`.
  -- Lift `Q` with this filtration. An isogeny that preserves it then lifts too.
  have near {t : R.FramedWittPoint} (eq : ⟦t⟧ = Q) : t.IsAdapted f := by
    subst eq
    exact ((isStandardIn_of_isHodgeFrame frame lattice).map
      v.ofWitt.span_natCast_le_comap).inv_mul_mem_iff.1 close
  obtain ⟨t₀, represents⟩ := Q.exists_rep
  obtain ⟨y, a, level, lift⟩ : ∃ y a, a.1 ∈ T.K ∧ Q.HasLift (.ofCone (y, 1)) a f :=
    represents ▸ exists_hasLift (near represents)
  -- The lift `y` lies over a parallel transport `w` of some representative `t`.
  obtain ⟨t, w, rfl, rfl, moved : t.IsParallelTransport w, filtration : w.flag R.hodge = f,
    values : (Point.ofCone (y, 1)).IsAbove (v.ring.subtype.comp w.x)⟩ := id lift
  refine ⟨y, t.a, t.c.fibreMap y w.h, lift, level, fun g isogenous r levi integral ↦ ?_⟩
  -- Let `χ` be the isogeny from `t` to `g t`, and `j` the frame of `g`. The frame `j f q = f r`
  -- gives the lattice of `g t`, nearly its Hodge filtration, and the filtrations of both `j w` and
  -- `w`.
  obtain ⟨χ, _, -, isogeny : t.IsIsogenous (g • t) χ _⟩ := isogenous
  let j := v.toComplexGL g.frame
  obtain ⟨q, hq, q_eq⟩ : ∃ q ∈ R.hodge.parabolic v.ring R.hodge.μ, j * f * q.rationalize = f * r :=
    integral.imp fun q ↦ .imp_right fun eq ↦ by simp [eq, j, mul_assoc]
  have target : (g • t).IsAdapted (f * r) :=
    q_eq ▸ ((near rfl).smul g).mul ⟨q, R.hodge.parabolic_bot_le hq, rfl⟩
  have image : (j • w).flag R.hodge = w.flag R.hodge :=
    calc _ = (↑(j * f) : R.hodge.Flag ℂ) := congrArg (j • ·) filtration
      _ = ↑(f * r) := by
        rw [← q_eq, QuotientGroup.mk_mul_of_mem (j * f) (ChevalleyLattice.map_mem_parabolic _ hq).2]
      _ = _ := by rw [QuotientGroup.mk_mul_of_mem _ (R.hodge.levi_le_parabolic levi).2, filtration]
  -- It differs from `f` by the Levi subgroup. Hence `χ` lifts at `f`, so links the two transports.
  have link : t.c.IsHeckeTranslate t.c χ w (j • w) :=
    (isogeny.of_mem_levi (near rfl) target (by simpa)).isHeckeTranslate moved
      (moved.smul g) filtration image
  -- As it links `y` to itself, it is a rational automorphism `δ`, integral if `g` keeps the
  -- lattice.
  obtain ⟨δ, away : (Symmetry.hecke T δ).away p = χ.away p, integral, ratAct_eq, gauge⟩ :=
    link.exists_hecke v.ring.subtype values
  have levels : g.1 * t.a = t.a * χ.away p := isogeny.a_eq
  have form : g.IsRationalForm y t.a (t.c.fibreMap y w.h) δ :=
    { ratAct_eq
      away_eq := by simp [away, levels, mul_assoc]
      injective := Chart.mul_fibreMap_injective values w.h
      gauge := by simpa [j] using gauge }
  exact ⟨δ, form, fun eq ↦ integral (isogeny.mem_integralGroup (congrArg PointModP.lattice eq))⟩

/-- Let `ε` be a rational form of `η` that is integral at `p`, in a level structure `a` that is `1`
modulo `T.M`. If `F η`, `F η⁻¹` are integral away from `p`, then `F ε`, `F ε⁻¹` are integral. -/
theorem StructureGroup.IsRationalForm.isHecke {x a E ε} (form : η.IsRationalForm x a E ε)
    (level : a.1 ∈ T.K) (integral : .hecke T ε ∈ T.integralGroup p) (F) (pos : 0 < F)
    (den : FiniteAdele.HasDenominator F η.1.1) : D.IsHecke F ε := by
  -- Away from `p` the map `ε` is `a⁻¹ η a`, and `a` is integral with an integral inverse.
  have conj : FiniteAdele.HasDenominator F ((Symmetry.hecke T ε).away p).1 := by
    simpa [form.away_eq] using (den.mul_left_of_mem (inv_mem level.2)).mul_right_of_mem level.2
  have bounded := Symmetry.isIntegralUpToPow_of_mem_integralGroup integral
  exact ⟨pos, ε.2, by simpa using! Symmetry.hasDenominator_adelicMatrix bounded pos conj⟩

namespace PrimeFieldPoint

/-- The identity is a self-isogeny. -/
theorem IsSelfIsogeny.one : B.IsSelfIsogeny 1 :=
  ⟨one_smul .., by simp [v.abs.matrixNorm_le_iff], .one_left _, by simp⟩

variable (B η) in
/-- A *rational lift*: a point `x` of the domain at which `η` and the power `φ ^ f` of the descent
datum have rational forms `ε` and `δ`. In the construction `x` lifts a point isogenous to `B.P`, but
the structure does not record this point. It keeps only the constant `b` with which zeros transfer,
which grows with the distance between the two lattices. It imitates lifting an abelian variety over
a finite field, up to isogeny, together with an endomorphism and a power of Frobenius. -/
structure RationalLift where
  /-- The lift. -/
  x : D.domain
  /-- Its prime-to-`p` level structure. -/
  a : T.primeToPHeckeGroup p
  /-- The basis of its de Rham cohomology, as a matrix that maps `𝔤 ⊗ ℂ` onto the split form
  `R.hodge` of the noncompact part. -/
  E : Matrix (Fin m) (Fin n) ℂ
  /-- The rational form of `η`. -/
  ε : D.rationalGroup
  /-- The rational form of a power of the descent datum. -/
  δ : D.rationalGroup
  /-- The exponent of this power. -/
  f : ℕ
  /-- The constant of the transfer. In the construction it is `p ^ (N + 2)`, where the lattice of
  the isogenous point is within the distance `p ^ N` of the standard one. -/
  b : ℕ+
  /-- The map `ε` fixes `x`, and `a ε a⁻¹ = η.1` away from `p`, and `E ε = η.frame · E`. -/
  form : η.IsRationalForm x a E ε
  /-- If `F η` and `F η⁻¹` are integral away from `p`, then `F ε` and `F ε⁻¹` are integral. -/
  isHecke : ∀ F > 0, FiniteAdele.HasDenominator F η.1.1 → D.IsHecke F ε
  /-- The exponent is positive. -/
  pos : 0 < f
  /-- The map `δ` fixes `x` and satisfies the same two equations for `φ ^ f`. -/
  frobeniusForm : (B.descentDatum ^ f).IsRationalForm x a E δ
  /-- Integral forms with zeros of high order at the neighbours of `x` are `p`-adically small at the
  given lift `y` of `B.P`. -/
  transfersVanishing : T.TransfersVanishing v b a x y
  /-- If `δ` is a polynomial in `ε`, and `τ s` bounds the tower, `p` and a denominator `F` of `ε`,
  then the constant is at most `τ (s + 65)`. `SmallLift` chooses `η` so that `δ` is such a
  polynomial. -/
  b_le : δ.1.1.map (↑) ∈ Algebra.adjoin ℂ {ε.1.1.map ((↑) : ℚ → ℂ)} → ∀ {σ τ s F},
    T.IsBoundedQuasiSplit σ τ s → p ≤ τ s → F ≤ τ s → D.IsHecke F ε → b ≤ τ (s + 65)

namespace IsSelfIsogeny

variable (self : B.IsSelfIsogeny η)
include self

/-- Let the self-isogeny `η` act on the isocrystal by a matrix `j` with the eigenvalues `d`, and let
it come from a rational automorphism `ε` that fixes a point of the domain (`IsRationalForm`), with
`F ε` and `F ε⁻¹` integral. Then the projection onto the vectors fixed by `j` has entries of
absolute value at most `(2 F) ^ (n m)` at `v`, where `n` is the dimension of `𝔤` and `m` that of its
noncompact part. -/
theorem matrixNorm_eigenProj_le {P d} (j_eq : (v.toComplexGL η.frame).1 = conjDiagonal P d)
    {x a E ε F} (form : η.IsRationalForm x a E ε) (hecke : D.IsHecke F ε) :
    v.abs.matrixNorm ((conjDiagonal P d).eigenProj 1) ≤ (2 * F) ^ (n * m) := by
  -- The surjection `E` carries `ε` to `j`. So the `d` are roots of the characteristic polynomial.
  let χ := (ε.1.1.map ((↑) : ℚ → ℂ)).charpoly
  have roots : χ.aeval d = 0 := conjDiagonal_injective P <| form.injective <| by
    simp only [← χ.aeval_algHom_apply, ← j_eq, aeval_intertwine form.gauge]
    simp [χ, aeval_self_charpoly]
  -- By Liouville's inequality they are `1` or far from `1`. Apply Lagrange's formula.
  have liouville (s) : d s ≠ 1 → ((2 * F) ^ n : ℝ)⁻¹ ≤ v.abs (d s - 1) :=
    hecke.inv_le_abs_sub_one x.2 form.ratAct_eq v
      (mem_spectrum_of_isRoot_charpoly (by simpa using congrFun roots s))
  have integral : v.abs.matrixNorm (conjDiagonal P d) ≤ 1 :=
    j_eq ▸ v.matrixNorm_le_one_iff.2 (B.mem_generalLinear self.smul_eq).1
  simpa [pow_mul] using matrixNorm_eigenProj_conjDiagonal_le_pow integral le_rfl
    (mod_cast Nat.one_le_pow _ _ (by positivity [hecke.pos])) fun _ ↦ liouville

/-- **The projection onto the common fixed vectors is small.** Let `b = B.P.matrix` be the matrix of
the isocrystal `b σ` and `j = η.frame` that of the self-isogeny `η`. Let `η` and a positive power
`φ ^ f` of the descent datum have rational forms `ε` and `δ` at a point `x` of the domain
(`IsRationalForm`). Let `F ε` and `F ε⁻¹` be integral and `δ` a complex polynomial in `ε`. Then the
product of the projections of `b` and `j` onto their eigenspaces of `1`, which projects onto the
vectors fixed by both, has entries of absolute value at most `(p ^ 2 (2 F) ^ (n m)) ^ m` at `v`.
Here `n` is the dimension of `𝔤` and `m` that of its noncompact part. This is the hypothesis of
`exists_isTorusFrame_near`. -/
theorem matrixNorm_eigenProj_mul_le {x a E ε δ F} (form : η.IsRationalForm x a E ε)
    (hecke : D.IsHecke F ε) {f : ℕ} (pos : 0 < f)
    (frobeniusForm : (B.descentDatum ^ f).IsRationalForm x a E δ)
    (mem : δ.1.1.map (↑) ∈ Algebra.adjoin ℂ {ε.1.1.map ((↑) : ℚ → ℂ)}) :
    v.abs.matrixNorm ((v.toComplexGL B.P.matrix).1.eigenProj 1 *
      (v.toComplexGL η.frame).1.eigenProj 1) ≤ (p ^ 2 * (2 * F) ^ (n * m)) ^ m := by
  -- Let `j` and `b` have the eigenvalues `d` and `β` in a common eigenbasis.
  obtain ⟨P, β, d, b_eq, j_eq, -⟩ := self.exists_eigenbasis
  -- The surjection `E` carries `δ = G(ε)` to `b⁻¹ ^ f = G(j)`.
  obtain ⟨G, G_eq⟩ := Algebra.adjoin_mem_exists_aeval ℂ _ mem
  have inverse : G.aeval (conjDiagonal P d) = (v.toComplexGL (B.descentDatum ^ f).frame).1 :=
    form.injective (by simp only [← j_eq, aeval_intertwine form.gauge, G_eq, frobeniusForm.gauge])
  have power : β ^ f * G.aeval d = 1 := conjDiagonal_injective P <| by
    simp [← G.aeval_algHom_apply, inverse, B.frame_eq, ← b_eq, -GeneralLinearGroup.val_map_apply]
  -- Let `ν` be the eigenvalues of `b` times the projection for `j`. They are `1` where `β = d = 1`.
  let ν : Fin m → ℂ := β * Set.indicator {1} 1 ∘ d
  have both (s) : ν s = 1 ↔ β s = 1 ∧ d s = 1 := by by_cases one : d s = 1 <;> simp [ν, one]
  have one_le : (1 : ℝ) ≤ p := mod_cast NeZero.one_le
  have gap : 1 ∈ Set.range ν → ∀ s, ν s ≠ 1 → (p : ℝ)⁻¹ ≤ v.abs (ν s - 1) := by
    -- Where `d = 1` the power `β ^ f` is `G(1)⁻¹`, and a common fixed vector shows `G(1) = 1`. So
    -- the `ν` are roots of unity or zero.
    rintro ⟨s₀, fixed⟩ s ne
    have at_one : G.eval 1 = 1 := by simpa [(both s₀).1 fixed] using congrFun power s₀
    by_cases one : d s = 1
    · have root : β s ^ f = 1 := by simpa [one, at_one] using congrFun power s
      rw [show ν s = β s by simp [ν, one]] at ne ⊢
      exact not_lt.1 (mt (v.eq_one_of_pow_eq_one pos root) ne)
    · simpa [ν, one] using inv_le_one_of_one_le₀ one_le
  have b_le : v.abs.matrixNorm (conjDiagonal P β) ≤ p :=
    (v.abs.matrixNorm_le_iff p.cast_nonneg).2 fun i j ↦ by
      simpa [← b_eq, v.isPadic_abs.apply_prime, inv_mul_le_one₀, NeZero.pos] using!
        v.mem_ring_iff.1 (B.smul_matrix_mem_wittIntegers i j)
  have product_le : v.abs.matrixNorm (conjDiagonal P ν) ≤ p * (2 * F) ^ (n * m) := by
    rw [map_mul, ← applyFun_conjDiagonal]
    exact v.abs.matrixNorm_mul_le_mul b_le (self.matrixNorm_eigenProj_le j_eq form hecke)
  -- Its eigenspace for `1` is the common fixed space. Apply Lagrange's formula again.
  calc _ = v.abs.matrixNorm ((conjDiagonal P ν).eigenProj 1) := by
        rw [b_eq, j_eq, eigenProj_conjDiagonal_mul both]
    _ ≤ (p * (2 * F) ^ (n * m) * p) ^ Fintype.card (Fin m) :=
        matrixNorm_eigenProj_conjDiagonal_le_pow product_le
          (mod_cast Nat.pos_of_ne_zero (by positivity [hecke.pos, NeZero.pos p])) one_le gap
    _ = _ := by rw [Fintype.card_fin, mul_right_comm, sq]

/-- **Main result: a self-isogeny has a rational form.** Each self-isogeny `η` of the point `B.P`
over `𝔽_p` has a `RationalLift`. Its fields say the following. At some point `x` of the domain `η`
and a positive power of the descent datum come from rational automorphisms `ε` and `δ`. If `F` is a
denominator of `η.1` and its inverse, then `F ε` and `F ε⁻¹` are integral. Modular forms with zeros
of high order at the Hecke neighbours of `x` are `p`-adically small at the lift `y` of `B.P`
(`TransfersVanishing`), with a constant `b`. If `δ` is a polynomial in `ε`, and the term `τ s` of a
growth scale bounds `p`, a denominator of `ε` and the tower (`IsBoundedQuasiSplit`), then
`b ≤ τ (s + 65)`. In the proof `x` lifts a point isogenous to `B.P`; no field records this. -/
theorem nonempty_rationalLift : Nonempty (B.RationalLift η) := by
  -- Take a torus over `ℚ_p` through `b` and `j` near the standard lattice. Pass to the isogenous
  -- point whose lattice is adapted to it, and lift that with a Hodge filtration that the torus
  -- fixes.
  let A := (v.toComplexGL B.P.matrix).1.eigenProj 1 * (v.toComplexGL η.frame).1.eigenProj 1
  -- Let `p ^ e` be the size of the projection `A` onto the vectors fixed by `b` and `j`. It bounds
  -- the distance of the torus, and so the distance `p ^ N` of an adapted frame `h`.
  obtain ⟨e, e_le, lt⟩ : ∃ e : ℕ,
      p ^ e ≤ max 1 (v.abs.matrixNorm A) ∧ max 1 (v.abs.matrixNorm A) < p ^ (e + 1) :=
    exists_nat_pow_near (le_max_left ..) (mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨ϱ, isTorusFrame : R.hodge.IsTorusFrame v ϱ, η_mem : v.inFrame ϱ η.frame ∈ R.hodge.torus ℂ,
      b_mem : v.inFrame ϱ B.P.matrix ∈ R.hodge.torus ℂ,
      near : v.abs.IsBoundedWithInverse (p ^ (m * ((e + 1) * m))) ϱ⟩ :=
    self.exists_isTorusFrame_near (le_of_max_le_right lt.le)
  let N := m * ((e + 1) * m) + 1
  obtain ⟨h, frame : R.hodge.IsHodgeFrame v B.P.matrix h,
      close : v.abs.IsBoundedWithInverse (p ^ N) (v.toComplexGL h), h',
      second : h'⁻¹ * v.toComplexGL h ∈ R.hodge.parahoric v.dividedPowerIdeal, fixes, powers⟩ :=
    isTorusFrame.exists_adapted_isHodgeFrame R.characteristicBound_lt
      R.noncompact b_mem B.frobeniusGL_matrix B.position near
  -- The frame `h` is a Hodge frame, so its lattice is that of an isogenous point `Q`. Lift `Q`
  -- with the filtration of the second basis `h'`, which the torus fixes.
  obtain ⟨Q, isogenous : B.P.IsIsogenous Q, lattice : Q.lattice = h⟩ := exists_isIsogenous frame
  obtain ⟨x, a, E, lift : Q.HasLift (.ofCone (x, 1)) a h', level : a.1 ∈ T.K, rational⟩ :=
    exists_hasLift_isRationalForm (isogenous.matrix_eq ▸ frame) lattice second
  -- The lattices of `B.P` and `Q` are within `p ^ N`, so zeros transfer between their lifts.
  let b := p ^ (N + 2)
  have transfersVanishing : T.TransfersVanishing v b a x y :=
    isogenous.transfersVanishing B.lattice_eq lattice
      (v.isBoundedWithInverse_toComplexGL_iff.1 close) B.hasLift.choose_spec lift level
  -- The frame of `η` lies in the torus and is `1` modulo `p ^ 2`, so its matrix in the basis `h'`
  -- is integral and filtered. It is integral in the basis `h` of the same lattice. Hence `η` fixes
  -- `Q`, and it is a rational map `ε` that is integral at `p`.
  have kept : v.inFrame h' η.frame ∈ (R.hodge.parabolic v.ring R.hodge.μ).mapRat :=
    fixes _ η_mem self.congr
  have change : h'⁻¹ * v.toComplexGL h ∈ v.ring.generalLinear (Fin m) :=
    v.mapRat_le_generalLinear second
  have stable : v.toComplexGL (h⁻¹ * η.frame * h) ∈ v.ring.generalLinear (Fin m) := by
    simpa [mul_assoc] using
      mul_mem (mul_mem (inv_mem change) (v.mapRat_le_generalLinear kept)) change
  have same : η • Q = Q := isogenous.smul_eq lattice self.smul_eq stable
  obtain ⟨ε, form : η.IsRationalForm x a E ε,
      integral : η • Q = Q → Symmetry.hecke T ε ∈ T.integralGroup p⟩ :=
    rational η (same.symm ▸ .refl) 1 (one_mem _) (by simpa [mul_assoc] using inv_mem kept)
  -- For large `f = k!` the power `φ ^ f` of the descent datum is an isogeny at `Q`, and the inverse
  -- `b ^ f` of its frame is integral up to the Levi subgroup. So it is a rational map `δ` too.
  obtain ⟨k, φ_isogenous : Q.IsIsogenous (B.descentDatum ^ k.factorial • Q), r, levi,
      φ_integral : v.inFrame _ (B.P.matrix ^ k.factorial) * r ∈
        (R.hodge.parabolic v.ring R.hodge.μ).mapRat⟩ :=
    ((eventually_isIsogenous_pow_smul isogenous).and powers).exists
  set f := k.factorial
  have pos : 0 < f := k.factorial_pos
  obtain ⟨δ, frobeniusForm : (B.descentDatum ^ f).IsRationalForm x a E δ, -⟩ :=
    rational _ φ_isogenous r levi (by simpa [B.frame_eq] using φ_integral)
  refine ⟨{ x, a, E, ε, δ, f, form, pos, frobeniusForm, transfersVanishing
            b := ⟨b, NeZero.pos _⟩
            isHecke := form.isHecke level (integral same)
            b_le := fun mem {σ τ s F} hT p_le F_le hecke ↦ ?_ }⟩
  -- If `δ` is a polynomial in `ε`, the denominator of `ε` bounds `A`, hence `p ^ e`, `p ^ N` and
  -- `b`.
  have norm_le : v.abs.matrixNorm A ≤ (p ^ 2 * (2 * F) ^ (n * m)) ^ m :=
    self.matrixNorm_eigenProj_mul_le form hecke pos frobeniusForm mem
  have le : p ^ e ≤ (p ^ 2 * (2 * F) ^ (n * m)) ^ m := mod_cast e_le.trans <|
    max_le (mod_cast Nat.one_le_pow _ _ (by positivity [hecke.pos, NeZero.pos p])) norm_le
  have n_le : n ≤ τ.dim (s + 1) := hT.sizeLE_dim.dim_le
  have pow_le : p ^ N ≤ τ (s + 50) :=
    calc p ^ N = (p * p ^ e) ^ m ^ 2 * p := by ring
      _ ≤ (p * (p ^ 2 * (2 * F) ^ (n * m)) ^ m) ^ m ^ 2 * p := by gcongr
      _ ≤ τ (s + 50) := by
        small [R.isHodgeProjection_padic.dim_le.trans n_le, hT.dimAbsorbs_two_pow]
  show p ^ (N + 2) ≤ τ (s + 65)
  rw [pow_add]
  small

end IsSelfIsogeny

end PrimeFieldPoint

end HermitianDatum.CongruenceTower.DeRhamPrime


