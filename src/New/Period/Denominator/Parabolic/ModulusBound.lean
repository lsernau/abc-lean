import New.Period.Denominator.Parabolic.TwoLattices
import New.Period.Denominator.Parabolic.CongruentConjugate
import New.Period.Denominator.Parabolic.SmallOrbit

/-!
# The modulus of a preserved parabolic subalgebra is small

This file is step 4, the last, of the period bound: if `W` is prime to the prime `p` of the lift and
a parabolic subalgebra holds a Galois orbit modulo `W` (`IsModulus`), as at a point of `X₀(W)`, then
`W` is small (`IsParabolicDatum.modulus_le`, used in `Denominator.Main`). The parabolic subalgebra
is that of a grading `ν` of degrees `-1, 0, 1` in the torus of the lift `Λ`, which does not commute
with the simple ideal `𝔢` of the envelope `M` (`IsParabolicDatum`). The orbit is that of a grading
`h` of bounded degrees in this torus, which does not commute with `𝔢` either. The map `c ^ ν` is
`c ^ k` in
degree `k`, and its *lattice* is `c ^ (-ν) 𝒪ⁿ`. In brackets: `𝔰𝔩₂`, where `c ^ ν` is conjugation by
`diag(c, 1)`.

The tool is that a Hodge class which cannot commute with `[mt, mt]` on `𝔢` (`HasTwoValues`) has
bounded Galois conjugates in few lattices only (`ToralMark.hasFewLattices`). It cannot be applied to
the lattices that Galois preserves, as these are few anyway: for a prime `W` the group `Γ₀(W)` keeps
two up to scaling. So we look for a class that is bounded in many lattices which Galois need not
preserve. If `a ≡ 1` modulo `B`, then `a ^ ν` is so near to `1` at the primes of `B` that about `B`
lattices serve. A small Hodge norm needs `|a| = 1` at the infinite places, so a large `B` forces a
pole of `a`, and then `a ^ ν` preserves no lattice. But it can map one lattice to another, and the
two preserved lattices absorb a pole of the size of `W`. Below `u` is a Galois element, and `λ` is
`G.u`.
1. Let `L` split the torus. Take `λ` on the unit circle in a quadratic extension, with conjugate
   `ς λ` over `L`, such that `|λ| ≈ |W|` at the chosen places over `W`. There `a = ς λ / λ` has a
   pole, `a ≡ 1` modulo some `B` at other places, and `W` is at most a small number times a power of
   `B`, the *depth* (`CongruentConjugate`). [For `W = 5`, `π = 2 + i` and `λ = π / π̄` we have
   `a - 1 = -8 i / π²` and `B = 8`.]
2. Over a small extension each `u` in the Galois image preserves the lattices of `λ ^ ν` and
   `(ς λ) ^ ν` in `𝔢` (`SmallOrbit`), and so nearly in an algebra `𝔟 ρ ⊇ 𝔢` that is defined at the
   lift (`TwoLattices`). [For `u ∈ Γ₀(W)` the matrix `diag(λ, 1) u diag(λ, 1)⁻¹` is integral at
   the chosen places.]
3. The class is `a ^ ν` on `𝔟 ρ`, as a map between two components of `𝔤 ⊗ F` (`graphMark`), so that
   source and target have their own lattices, those of `(ς λ) ^ ν` and `λ ^ ν`. There the conjugate
   `u a ^ ν u⁻¹` is the product of `λ ^ ν u λ ^ (-ν)` and `(ς λ) ^ ν u⁻¹ (ς λ) ^ (-ν)`, so bounded.
4. Where `a ≡ 1` modulo `B`, take `t` with `|t| ≈ |B|` and `ς t = t`, and `e ∈ 𝔢` of degree `-1`.
   The maps `g r = (t λ) ^ ν exp (r e)` have the denominator `B`, which `u a ^ ν u⁻¹ ≡ 1` cancels.
   They give about `B` lattices, so `B` is small. [`g r (g r')⁻¹` is lower triangular with the entry
   `(r - r') / (t λ)`, which is integral only if `B` nearly divides `r - r'`.]
-/

open ConjAct Matrix Submodule PadicPlace LieLattice AbsoluteValue

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
    {y : Fin n → ℝ}

namespace CongruenceTower.AdaptedLift

variable {k : IntermediateField ℚ ℂ} {M V : Submodule ℚ (Fin n → ℚ)}
  {Λ : T.AdaptedLift σ τ s k y M V} {l : ℕ} [Fact l.Prime] {v : PadicPlace l}
  {𝔢 : Submodule ℂ (Fin n → ℂ)} {ν : Fin n → ℂ} {a c : ℂˣ} {u : T.K} {m N : ℕ}

/-! The algebra `𝔟 ρ`, where `ρ` is the `component` of `ν` in `𝔢`. In the subalgebra of the integer
degrees of `ρ`, the nonzero degrees generate the ideal `𝔟 ρ` (`nonzeroDegreeIdeal`). It contains
`𝔢`, and unlike `𝔢` it is made from the torus alone, so it makes sense at the lift, where the class
of part 3 has to be defined. It can be larger: for the diagonal `M = 𝔢 = 𝔰𝔩₂` in `𝔤 = 𝔰𝔩₂ ⊕ 𝔰𝔩₂` it
is `𝔤`.

Letters. The lift `Λ` is given over `k`. The letter `u` is mostly an element of the Galois image
over `k`; `a` and `c` are numbers. At the lift put `𝐴 a = a ^ ν ∘ proj (𝔟 ρ)`. At the place `v` put
`𝑡 c = c ^ ν`, and let `π` be the projection onto `𝔟 ρ`; here `ν` and `ρ` are carried
to `y` by the isogeny from the lift. The integer `N` is a common denominator for the torus
(`IsCommonDenominator`), and a multiple of the small integers up to which absolute values are
prescribed. The constants at a place are powers of `𝑏 = 1 / |N|`, and `𝑄` clears all of them. -/

local notation "𝑏" => (v.abs N)⁻¹
local notation "𝑄" => N ^ 60
local notation "ρ" => component Λ 𝔢 ν
local notation "𝔟" => D.nonzeroDegreeIdeal
local notation "π" => D.proj (𝔟 (ToralLift.transport v (toToralLift Λ) ρ))
local notation "𝑡" => D.gradingCocharacter (ToralLift.transport v (toToralLift Λ) ν)
local notation "𝐴" a:max => Units.val (D.gradingCocharacter ν a) * D.proj (𝔟 ρ)

/-! ### The ideal `𝔟 ρ` and the local estimates for parts 2, 3 and 4 -/

namespace IsParabolicDatum

variable (data : Λ.IsParabolicDatum 𝔢 1 ν)
  (common : Λ.IsCommonDenominator (τ.dim (s + 10 ^ 3)) N) (l_ne : l ≠ Λ.p)
  (hu : u ∈ T.galoisImage k y)
include data

/-- The ideal `𝔟 ρ` is semisimple. -/
theorem isSemisimpleSubalgebra_nonzeroDegreeIdeal :
    D.IsSemisimpleSubalgebra (𝔟 (Λ.transport v ρ)) := by
  -- This holds once a positive multiple of the image of `ρ` is a grading. The image of
  -- `(9 n)! ρ` is one, and the isogeny is linear.
  have graded : D.IsBoundedGrading _ (Λ.transport v ((9 * n).factorial • ρ)) :=
    data.ρ_graded.actionAt ..
  rw [ToralLift.transport, mulVec_smul] at graded
  exact graded.isSemisimpleSubalgebra_nonzeroDegreeIdeal D.isKilling

/-- The isogeny from the lift takes `a ^ ν ∘ proj (𝔟 ρ)` to `𝑡 a ∘ π`. -/
theorem conj_eq :
    toConjAct (v.actionAt Λ.w) • ((D.gradingCocharacter ν a).1 * D.proj (𝔟 ρ)) = (𝑡 a).1 * π := by
  -- The isogeny is an automorphism, so conjugation by it carries each factor along.
  have aut := actionAt_mem_autGroup v Λ.w
  have value : toConjAct (v.actionAt Λ.w) • (D.gradingCocharacter ν a).1 = (𝑡 a).1 :=
    congrArg Units.val (D.conj_gradingCocharacter data.graded aut a)
  -- For the projection, the isogeny maps `𝔟 ρ` onto the ideal of the image of `ρ`.
  rw [smul_mul', value, D.conj_proj aut, map_nonzeroDegreeIdeal aut]

/-- As `ν` normalises the ideal `𝔟 ρ`, the map `c ^ ν` commutes with the projection onto it. -/
theorem commute_value : Commute (𝑡 c).1 π := by
  -- Both vectors come from the torus, so they commute.
  have abelian : ⁅Λ.transport v ρ, Λ.transport v ν⁆ = 0 := by
    rw [← IsHom.mulVec_lie (actionAt_mem_autGroup v _),
      Λ.isTorusAt.lie_eq_zero data.ρ_mem data.mem_torus, mulVec_zero]
  -- So `ν` has degree zero for `ρ`, and `π` commutes with `ad ν`, hence with `c ^ ν`.
  have degree : Λ.transport v ν ∈ D.degrees (Λ.transport v ρ) .univ :=
    mem_degrees_of_subset (mem_degreePart_zero.2 abelian)
  have commute : Commute π (D.ad ℂ (Λ.transport v ν)) :=
    (D.commute_ad_proj (isIdeal_nonzeroDegreeIdeal.normalizes degree)).symm
  exact ((data.graded.actionAt ..).commute_gradingCocharacter commute).symm

include l_ne

variable (v) in
/-- Off `p` the degrees of `ρ` on `M_ℂ` are integers: it acts as `ν` on `𝔢` and as zero on the
other simple ideals. -/
theorem le_degrees_univ : M.complexSpan ≤ D.degrees (Λ.transport v ρ) .univ := by
  -- The algebra `M_ℂ` normalises its ideal `𝔢`. The normaliser is the sum of `𝔢`, on which the
  -- projection of `ν` acts as `ν`, and the centraliser, which it kills.
  calc M.complexSpan ≤ 𝔢.normalizer := data.normalizes
    _ ≤ D.degrees (D.proj 𝔢 *ᵥ Λ.transport v ν) .univ :=
      data.normalizer_le_degrees_proj (data.graded.actionAt ..) (data.normal l_ne)
    _ = _ := by rw [data.transport_eq l_ne]

/-- Off `p` the envelope `M_ℂ` normalises the ideal `𝔟 ρ`. -/
theorem le_normalizer : M.complexSpan ≤ (𝔟 (Λ.transport v ρ)).normalizer :=
  (data.le_degrees_univ v l_ne).trans isIdeal_nonzeroDegreeIdeal.normalizes

variable (v) in
/-- Off `p` the ideal `𝔟 ρ` contains `𝔢`, as `ρ` normalises `𝔢` and does not commute with it. -/
theorem ideal_le_nonzeroDegreeIdeal : 𝔢 ≤ 𝔟 (Λ.transport v ρ) :=
  data.le_nonzeroDegreeIdeal (data.ad_mem _ (data.transport_mem l_ne))
    (data.le.trans (data.le_degrees_univ v l_ne)) (data.ρ_moves l_ne)

variable (v) in
/-- Off `p` the grading `ν` acts on the ideal `𝔟 ρ` as its projection to `𝔢`. -/
theorem sub_proj_mem :
    Λ.transport v ν - D.proj 𝔢 *ᵥ Λ.transport v ν ∈ (𝔟 (Λ.transport v ρ)).centralizer := by
  -- The image of `ρ` is the projection `a` of `ν` to `𝔢`.
  rw [data.transport_eq l_ne]
  -- As `ν` has the degrees `-1, 0, 1` and normalises the semisimple algebra `𝔢`, the difference
  -- `ν - a` kills the vectors of nonzero degree for `a`, which generate the ideal.
  exact data.sub_proj_mem_centralizer_nonzeroDegreeIdeal
    (short := data.graded.actionAt ..) (normal := data.normal l_ne)

variable (v) in
/-- The vector `e` of part 4: off `p` the ideal `𝔢` has a nonzero vector of degree `-1` for `ν` and
of norm one at `v` that is defined over the completion of the splitting field of the torus. That is,
it is fixed by the automorphisms of `ℂ` over this field that preserve the absolute value. -/
theorem exists_supNorm_eq_one : ∃ e ∈ 𝔢 ⊓ D.degreePart (Λ.transport v ν) (-1), e ≠ 0 ∧
    v.abs.supNorm e = 1 ∧ ∀ ψ, v.Carries (D.splittingField Λ.𝔷) v ψ → ψ ∘ e = e := by
  -- The part of degree `-1` is nonzero, as `ν` normalises `𝔢` and does not commute with it.
  have ne_bot : 𝔢 ⊓ D.degreePart (Λ.transport v ν) (-1) ≠ ⊥ :=
    data.inf_degreePart_ne_bot (data.graded.actionAt ..) (data.normal l_ne) (data.moves l_ne)
  -- It has a vector of norm one that is fixed by every `ψ` that keeps this part.
  obtain ⟨e, he, ne, norm_eq, fixed⟩ := v.exists_supNorm_eq_one (mt bot_unique ne_bot)
  refine ⟨e, he, ne, norm_eq, fun ψ carries ↦ fixed ψ fun x hx ↦ ⟨?_, ?_⟩⟩
  · -- The ideal `𝔢` is defined over the splitting field.
    exact data.ringEquiv_comp_mem carries.fixes x hx.1
  · -- So is the cocharacter `ν`, and `ψ` keeps its degrees.
    exact comp_mem_degrees_actionAt carries (data.graded.mem_cocharacters data.mem_torus) hx.2

include hu

/-- Off `p` the Galois image commutes with the projection onto the ideal `𝔟 ρ`: it moves `ρ` as an
inner automorphism `g` of `M` does, and `M` normalises the ideal. -/
theorem commute_actionAt : Commute (v.actionAt u).1 π := by
  obtain ⟨g, hg, agrees⟩ := Λ.exists_mem_elementaryGroup v hu
  have aut := actionAt_mem_autGroup v u
  set x := Λ.transport v ρ
  have moves : g.1 *ᵥ x = (v.actionAt u).1 *ᵥ x :=
    agrees x (Λ.envelope_le (data.le (data.transport_mem l_ne)))
  -- An automorphism maps `𝔟 x` onto the ideal of the image of `x`, and `g` keeps `𝔟 x`.
  have keeps : 𝔟 (g.1 *ᵥ x) = 𝔟 x := by
    rw [← map_nonzeroDegreeIdeal (elementaryGroup_le_autGroup hg),
      map_eq_of_mem_elementaryGroup hg (data.le_normalizer l_ne)]
  -- So `u` maps `𝔟 x` onto `𝔟 (u x) = 𝔟 (g x) = 𝔟 x`.
  refine D.commute_proj aut ?_
  rw [← map_le_iff_le_comap, map_nonzeroDegreeIdeal aut, ← moves, keeps]

omit hu

/-- Off `p` let `A` be the projection onto the ideal `𝔟 ρ ⊇ 𝔢` followed by `a ^ ν`, carried to `y`.
On `𝔢` it has the eigenvalue `1` in degree `0` and `a ≠ 1` in degree `1`. So it fixes a nonzero
vector in each nonzero `[mt, mt]`-module in `𝔢`, and its Killing adjoint has an eigenvector for `a`
in `𝔢` (`HasTwoValues`). -/
theorem hasTwoValues (a_ne : 1 ≠ (a : ℂ)) :
    D.HasTwoValues (D.derivedMumfordTateAlgebra y).complexSpan 𝔢 a
    (toConjAct (v.actionAt Λ.w) • (𝐴 a)) := by
  rw [data.conj_eq]
  let A := (𝑡 a).1 * π
  have short := data.graded.actionAt v Λ.w
  have regular : (D.killing ℂ).NondegenerateOn (𝔟 (Λ.transport v ρ)) :=
    data.isSemisimpleSubalgebra_nonzeroDegreeIdeal.nondegenerate
  have proj {x} (hx : x ∈ 𝔢) : π *ᵥ x = x :=
    regular.orthogonalProj_eq_self_iff.2 (data.ideal_le_nonzeroDegreeIdeal v l_ne hx)
  -- The matrix `A` fixes the vectors of `𝔢` that commute with the torus, so with `ν`.
  have fixes (t) (ht : t ∈ 𝔢 ⊓ (Λ.torusAt v).centralizer) : A *ᵥ t = t := by
    rw [← mulVec_mulVec, proj ht.1]
    exact gradingCocharacter_mulVec_eq_self short
      (mem_centralizer_iff.1 ht.2 _ ⟨ν, data.mem_torus, rfl⟩)
  -- A vector `e ∈ 𝔢` of degree `-1` is an eigenvector of the adjoint of `A`, for the value `a`.
  obtain ⟨e, ⟨e_mem, degree : e ∈ D.degreePart _ (-1)⟩, e_ne, -⟩ :=
    data.exists_supNorm_eq_one v l_ne
  have adjoint : D.killingAdjoint A = π * (𝑡 a⁻¹).1 := by
    rw [D.isKilling.killingAdjoint_mul, D.isKilling.killingAdjoint_proj, map_inv,
      D.isKilling.killingAdjoint_of_mem_autGroup (gradingCocharacter_mem_autGroup short)]
  have eigen : D.killingAdjoint A *ᵥ e = a.1 • e := by
    rw [adjoint, ← mulVec_mulVec, gradingCocharacter_mulVec short degree, mulVec_smul, proj e_mem]
    simp
  -- For an adapted lift each nonzero `[mt, mt]`-module in `𝔢` has a nonzero vector that commutes
  -- with the torus. So `fixes` gives the value `1`, and `eigen` the value `a`.
  refine ⟨a_ne, fun S le ne stable ↦ ?_, e, e_mem, e_ne, eigen⟩
  obtain ⟨t, ht, t_ne, toral⟩ := Λ.isAdapted.exists_mem_centralizer_torusAt v
    Λ.isBoundedQuasiSplit.toIsSmall Λ.degreeHeightLE.1 l_ne (le.trans data.le) ne stable
  exact ⟨t, ht, t_ne, fixes t ⟨le ht, toral⟩⟩

omit l_ne
include common

/-- The number `N` clears the projection onto `𝔟 ρ`. -/
theorem matrixNorm_proj_le : v.abs.matrixNorm π ≤ 𝑏 :=
  common.proj_nonzeroDegreeIdeal_le v _ data.ρ_mem data.ρ_graded (Nat.factorial_pos _)

include l_ne in
/-- At a place `v` not over `p`, carry `ν` to `y` by the isogeny, project it to `𝔢` and apply
`c ^ ν`. The result has norm at most `𝑏 ^ 2 = 1 / |N| ^ 2`, for the common denominator `N` of the
torus and every `c`. -/
theorem supNorm_value_mulVec_proj_le :
    v.abs.supNorm ((𝑡 c).1 *ᵥ D.proj 𝔢 *ᵥ Λ.transport v ν) ≤ 𝑏 ^ 2 := by
  -- The map `c ^ ν` fixes this component, which is also the component of `ν` in `𝔟 ρ`.
  set x := Λ.transport v ν
  have fixed : (D.gradingCocharacter x c).1 *ᵥ D.proj 𝔢 *ᵥ x = D.proj 𝔢 *ᵥ x :=
    gradingCocharacter_mulVec_eq_self (data.graded.actionAt v Λ.w)
      (D.proj_mem_inf_kerAd (data.normal l_ne) (lie_self x)).2
  have component : π *ᵥ x = D.proj 𝔢 *ᵥ x :=
    data.isSemisimpleSubalgebra_nonzeroDegreeIdeal.orthogonalProj_eq_of_sub_mem_centralizer
      (data.ideal_le_nonzeroDegreeIdeal v l_ne (orthogonalProj_mem x)) (data.sub_proj_mem v l_ne)
  grw [fixed, ← component, supNorm_mulVec_le_of_le (data.matrixNorm_proj_le common),
    common.supNorm_le v _ data.mem_torus data.graded, sq]

/-- **A lattice that is preserved in `𝔢` is nearly preserved in `𝔟 ρ`** (part 2). Let `u` preserve
the part in `𝔢` of the lattice of `c ^ ν` (`IsParabolicDatum.latticeStabilizer`). If the place
divides `p`, let `|N| ≤ |c| ≤ 1 / |N|`. Then `c ^ ν u c ^ (-ν)`, preceded or followed by the
projection onto `𝔟 ρ`, has norm at most `1 / |N| ^ 25`. -/
theorem matrixNorm_conj_mul_proj_le (unit : l = Λ.p → v.IsUnitUpTo N c)
    (keeps : u ∈ data.latticeStabilizer c) :
    let g := 𝑡 c * v.actionAt u * (𝑡 c)⁻¹
    v.abs.matrixNorm (g.1 * π) ≤ 𝑏 ^ 25 ∧ v.abs.matrixNorm (π * g.1) ≤ 𝑏 ^ 25 := by
  intro g
  have good := common.good v
  have integral : v.abs.IsBoundedWithInverse 1 (v.actionAt u) := isBoundedWithInverse_actionAt v u
  have proj_le : v.abs.matrixNorm π ≤ 𝑏 := data.matrixNorm_proj_le common
  obtain l_eq | l_ne := eq_or_ne l Λ.p
  · -- Over `p` all factors are bounded.
    have bounded : v.abs.IsBoundedWithInverse (𝑏 ^ 5) (𝑡 c) :=
      data.isBoundedWithInverse common (unit l_eq)
    have g_le := calc v.abs.matrixNorm g.1
      _ ≤ 𝑏 ^ 5 * 1 * 𝑏 ^ 5 := ((bounded.mul integral).mul bounded.inv).le
      _ = 𝑏 ^ 10 := by ring
      _ ≤ 𝑏 ^ 24 := pow_le_pow_right₀ good.one_le_bound (by simp)
    constructor
    · grw [matrixNorm_mul_le_mul g_le proj_le, ← pow_succ]
    · grw [matrixNorm_mul_le_mul proj_le g_le, ← pow_succ']
  -- Elsewhere `c ^ ν` and `u` keep the algebras `𝔢` and `𝔟 ρ`, and so does the automorphism `g`.
  have short := data.graded.actionAt v Λ.w
  have u_aut := actionAt_mem_autGroup v u
  have c_aut := gradingCocharacter_mem_autGroup (t := c) short
  have g_aut : g ∈ D.autGroup ℂ := mul_mem (mul_mem c_aut u_aut) (inv_mem c_aut)
  have c_keeps : Commute (𝑡 c).1 (D.proj 𝔢) :=
    .symm (short.commute_gradingCocharacter (D.commute_ad_proj (data.normal l_ne)).symm)
  have u_keeps : Commute (v.actionAt u).1 (D.proj 𝔢) :=
    D.commute_proj u_aut (Λ.actionAt_mulVec_mem data.toIsIdeal keeps.1)
  have keeps_𝔢 : Commute g.1 (D.proj 𝔢) :=
    (c_keeps.mul_left u_keeps).mul_left c_keeps.units_inv_left
  have keeps_𝔟 : Commute g.1 π :=
    (data.commute_value.mul_left (data.commute_actionAt l_ne keeps.1)).mul_left
      data.commute_value.units_inv_left
  -- The map `g` keeps the lattice `c ^ ν 𝒪ⁿ`, as `u` keeps `𝒪ⁿ`.
  have keeps_lattice (z) :
      v.abs.supNorm ((𝑡 c)⁻¹.1 *ᵥ g.1 *ᵥ z) = v.abs.supNorm ((𝑡 c)⁻¹.1 *ᵥ z) :=
    calc _ = v.abs.supNorm ((v.actionAt u).1 *ᵥ (𝑡 c)⁻¹.1 *ᵥ z) := by
          simp [g, ← mul_assoc, -coe_units_inv]
      _ = _ := integral.supNorm_mulVec_eq
  -- It keeps the norm on `𝔢`, as `u` keeps the norm of `c ^ ν x` for `x = c ^ (-ν) z ∈ 𝔢`.
  have keeps_norm (z) (hz : z ∈ 𝔢) : v.abs.supNorm (g.1 *ᵥ z) = v.abs.supNorm z := by
    let x := (𝑡 c)⁻¹.1 *ᵥ z
    have hx : x ∈ 𝔢 := data.nondegenerate.mulVec_mem_of_commute c_keeps.units_inv_left hz
    calc _ = v.abs.supNorm ((𝑡 c * v.actionAt u).1 *ᵥ x) := by simp [g, x, -coe_units_inv]
      _ = v.abs.supNorm ((𝑡 c).1 *ᵥ x) := keeps.2 ⟨l, v⟩ x hx
      _ = _ := by simp [x, -coe_units_inv]
  -- So `g π = π g` is bounded, because `ν` acts on `𝔟 ρ ⊇ 𝔢` as its projection to `𝔢`.
  rw [← keeps_𝔟, and_self]
  exact good.matrixNorm_mul_proj_le short (common.supNorm_le v _ data.mem_torus data.graded)
    keeps_lattice g_aut data.toIsSemisimpleSubalgebra keeps_𝔢 keeps_norm
    data.isSemisimpleSubalgebra_nonzeroDegreeIdeal (le := data.ideal_le_nonzeroDegreeIdeal v l_ne)
    keeps_𝔟 proj_le (acts := data.sub_proj_mem v l_ne)

/-- **Preserved lattices bound the Galois conjugates** (part 3). Let the Galois image over `k`
preserve the parts in `𝔢` of the lattices of `c ^ ν` and `c' ^ ν` (`latticeStabilizer`). Let `t` be
a unit up to `N` at `v`, and likewise `c` and `c'` if `v` lies over `p`. Then
`N⁶⁰ (t c) ^ ν A (t c') ^ (-ν)` is integral at `v` for all Galois conjugates `A` of
`(c' / c) ^ ν ∘ proj (𝔟 ρ)` (`IsBoundedBlock`). -/
theorem isBoundedBlock_of_le_latticeStabilizer {c' t : ℂˣ}
    (keeps : T.galoisImage k y ≤ data.latticeStabilizer c ⊓ data.latticeStabilizer c')
    (unit : v.IsUnitUpTo N t)
    (hc : l = Λ.p → v.IsUnitUpTo N c) (hc' : l = Λ.p → v.IsUnitUpTo N c') :
    Λ.IsBoundedBlock k v 𝑄 (𝐴 (c' / c)) (𝑡 (t * c)) (𝑡 (t * c')) := fun u hu ↦ by
  -- Put `g c u = c ^ ν u c ^ (-ν)`. The matrix is the product of `g c u π` and `π g c' u⁻¹`,
  -- conjugated by `t ^ ν`.
  let g (c) (u : T.K) := 𝑡 c * v.actionAt u * (𝑡 c)⁻¹
  have middle : (𝑡 (c' / c)).1 * π = (𝑡 c)⁻¹.1 * π * (π * (𝑡 c').1) := by
    rw [mul_assoc, ← mul_assoc π, isIdempotentElem_orthogonalProj .., ← data.commute_value,
      ← mul_assoc, div_eq_inv_mul, map_mul, map_inv, Units.val_mul]
  -- Both are bounded, as the lattices of `c` and `c'` are preserved in `𝔢`.
  have first : v.abs.matrixNorm ((g c u).1 * π) ≤ 𝑏 ^ 25 :=
    (data.matrixNorm_conj_mul_proj_le common hc (keeps hu).1).1
  have second : v.abs.matrixNorm (π * (g c' u⁻¹).1) ≤ 𝑏 ^ 25 :=
    (data.matrixNorm_conj_mul_proj_le common hc' (keeps (inv_mem hu)).2).2
  have value : v.abs.IsBoundedWithInverse (𝑏 ^ 5) (𝑡 t) := data.isBoundedWithInverse common unit
  calc _ = v.abs.matrixNorm ((𝑡 t).1 * ((g c u).1 * π) * (π * (g c' u⁻¹).1 * (𝑡 t)⁻¹.1)) := by
        rw [map_mul _ u, map_mul _ (v.actionAt u), mul_smul, data.conj_eq, middle]
        simp only [g, units_smul_def, ofConjAct_toConjAct, map_mul, map_inv, _root_.mul_inv_rev,
          Units.val_mul, mul_assoc]
    _ ≤ 𝑏 ^ 5 * 𝑏 ^ 25 * (𝑏 ^ 25 * 𝑏 ^ 5) := matrixNorm_mul_le_mul
        (matrixNorm_mul_le_mul value.le first) (matrixNorm_mul_le_mul second value.inv_le)
    _ = 𝑏 ^ 60 := by ring
    _ ≤ _ := v.inv_abs_pow_le common.pos le_rfl

include l_ne in
/-- **The congruence `a ≡ 1` modulo `B` cancels the denominator `B`.** At a place off `p` let
`|a - 1| ≤ |B| < 1` and `|N² B| ≤ |c| ≤ 1 / |N² B|`, and let `e ∈ M_ℂ` be integral. Put
`g c = c ^ ν exp (ad e)`, where `exp (ad e)` means `1` unless `e` is nilpotent (`expAdUnit`). Let
`A` be a Galois conjugate of the projection onto the ideal `𝔟 ρ` (`nonzeroDegreeIdeal`) followed by
`a ^ ν`. Then the matrix `𝑄 (g c) A (g (a c))⁻¹` is integral at the place (`IsBoundedBlock`). -/
theorem isBoundedBlock_of_abs_sub_one_le {B : ℕ} (dvd : l ∣ B) (near : v.abs (a - 1) ≤ v.abs B)
    (B_pos : 0 < B) (size : v.IsUnitUpTo (N * B * N) c) {e}
    (he : e ∈ M.complexSpan) (integral : v.abs.supNorm e ≤ 1) :
    Λ.IsBoundedBlock k v 𝑄 (𝐴 a) (𝑡 c * D.expAdUnit e) (𝑡 (a * c) * D.expAdUnit e) := fun u hu ↦ by
  -- The matrix is `a ^ x π a ^ (-ν)`, for the grading `x = g ν` with the denominator `B`.
  have short := data.graded.actionAt v Λ.w
  let g := 𝑡 c * D.expAdUnit e * v.actionAt u
  have aut : g ∈ D.autGroup ℂ := mul_mem
    (mul_mem (gradingCocharacter_mem_autGroup short) D.expAdUnit_mem_autGroup)
    (actionAt_mem_autGroup v u)
  let x := g.1 *ᵥ Λ.transport v ν
  have inner : Commute (D.expAdUnit e).1 π :=
    D.commute_expAdUnit_proj (data.le_normalizer l_ne he)
  have commute : Commute g.1 π :=
    (data.commute_value.mul_left inner).mul_left (data.commute_actionAt l_ne hu)
  -- The map `c ^ ν` costs a factor `1 / |B|`, which `a - 1` pays back. What remains is `𝑏 ^ 6` from
  -- `c ^ ν` and a factor `𝑏` for each of `exp (ad e)` and `ν`.
  have good := common.good v
  have value : v.abs.IsBoundedWithInverse (v.abs (N ^ 5 * (B * N) : ℕ))⁻¹ (𝑡 c) :=
    common.isBoundedWithInverse data.mem_torus data.graded (by rwa [← mul_assoc]) le_rfl
  have x_le := calc v.abs (a - 1) * v.abs.supNorm x
    _ ≤ v.abs B * ((v.abs (N ^ 5 * (B * N) : ℕ))⁻¹ * (𝑏 * 𝑏)) := by
      simp only [x, g, Units.val_mul, ← mulVec_mulVec]
      grw [value.supNorm_mulVec_le, good.supNorm_expAdUnit_mulVec_le integral,
        (isBoundedWithInverse_actionAt v u).supNorm_mulVec_eq,
        common.supNorm_le v _ data.mem_torus data.graded, near]
    _ = 𝑏 ^ 8 := by
      have abs_ne : v.abs B ≠ 0 := by simp [B_pos.ne']
      simp [field]
  -- As `a` is a unit, `a ^ (-ν)` is bounded. So is `a ^ x`, a polynomial in `(a - 1) ad x`.
  have unit : v.abs a = 1 := abs_eq_one_of_abs_sub_one_le dvd near
  have left : v.abs.matrixNorm (D.gradingCocharacter x a).1 ≤ (𝑏 ^ 8) ^ 3 :=
    IsBoundedGrading.matrixNorm_gradingCocharacter_le (short.map aut)
      (good.mono (le_self_pow₀ good.one_le_bound (by simp))) unit x_le
  have right : v.abs.matrixNorm (𝑡 a)⁻¹.1 ≤ 𝑏 ^ 5 :=
    (data.isBoundedWithInverse common (.of_dvd (by simp [unit]) (one_dvd _) common.pos)).inv_le
  -- Conjugation by `g` keeps `π` and turns `a ^ ν` into `a ^ x`. This gives the form of the matrix.
  have conj : g.1 * ((𝑡 a).1 * π) * g⁻¹.1 = (D.gradingCocharacter x a).1 * π := by
    rw [← D.conj_gradingCocharacter short aut]
    simp only [Units.val_mul _ g⁻¹, Units.val_mul g, mul_assoc, commute.units_inv_left.eq]
  have matrix_eq : (𝑡 c * D.expAdUnit e).1 * (toConjAct (v.actionAt (u * Λ.w)) • 𝐴 a) *
      (𝑡 (a * c) * D.expAdUnit e)⁻¹.1 = (D.gradingCocharacter x a).1 * π * (𝑡 a)⁻¹.1 := by
    rw [map_mul _ u, map_mul, mul_smul, data.conj_eq, ← conj]
    simp only [g, units_smul_def, ofConjAct_toConjAct, map_mul, _root_.mul_inv_rev,
      Units.val_mul, mul_assoc]
  -- Multiply the bounds for its three factors; `𝑄 = N ^ 60` clears the product.
  rw [matrix_eq]
  calc _
    _ ≤ (𝑏 ^ 8) ^ 3 * 𝑏 * 𝑏 ^ 5 :=
        matrixNorm_mul_le_mul (matrixNorm_mul_le_mul left (data.matrixNorm_proj_le common)) right
    _ = 𝑏 ^ 30 := by ring
    _ ≤ _ := v.inv_abs_pow_le common.pos (by simp)

end IsParabolicDatum

/-! ### The graph and the bound for the modulus (parts 3 and 4)

`G` (`CongruentConjugate`) gives the number `λ = G.u` in the quadratic extension `G.K` of the
splitting field `L`, the depth `B = G.B`, and the places `G.w l` over the primes of `B` at which
`a = ς λ / λ` is `1` modulo `B`; the places over the primes of `W` are the `chosen l`. The
conjugate `ς λ` over `L` is written `𝑢'`. The
number `t` on the unit circle has the absolute value of `B` at the `G.w l`. It lies in an extension
`Y.K` of `L` in which the primes of `B` split, and `Z.K` is the base change of `G.K` to `Y.K`, a CM
field. Its conjugation `ς = Z.ς` over `Y.K` fixes `t` and acts on `λ` as the conjugation of `G.K`.
`F` is the totally real subfield of `Z.K`, and `(𝔤 ⊗ F)_ℂ` is a sum of copies of `𝔤_ℂ`, the
*components*, one for each embedding of `F`. The absolute values of `λ` and `t` are prescribed up to
the common denominator `N`. -/

namespace IsParabolicDatum

variable (Θ : Λ.IsParabolicDatum 𝔢 1 ν) {W : ℕ}

section

variable {G : CongruentConjugate (D.splittingField Λ.𝔷) N W Λ.p}
  {Y : SplitQuadratic (D.splittingField Λ.𝔷) G.B} {t : ℂˣ} (ht : Y.IsUnitaryOfSize G.w N t)
  (common : Λ.IsCommonDenominator (τ.dim (s + 10 ^ 3)) N)

local notation "𝑢'" => G.u.map G.ς.toMonoidHom

section

include Θ ht common

/-- **The bound at the places of the congruence** (part 4). Let `l ∣ B`, so that `a = ς λ / λ` is
`1` modulo `B` at the place `G.w l`. Let the place `v` agree with `G.w l` on the real subfield of
`Y.K`, and let `e ∈ M_ℂ` be nilpotent and integral at `v`. Put `g c = c ^ ν exp (ad e)`. Then
`𝑄 (g (t λ)) A (g (t ς λ))⁻¹` is integral at `v` for all Galois conjugates `A` of
`a ^ ν ∘ proj (𝔟 ρ)` (`IsBoundedBlock`). -/
theorem isBoundedBlock_graph_of_eqOn (hl : l ∣ G.B)
    (above : Set.EqOn (G.w l).abs v.abs ↑(Y.K ⊓ Complex.totallyReal)) {e}
    (he : e ∈ M.complexSpan) (integral : v.abs.supNorm e ≤ 1) :
    Λ.IsBoundedBlock k v 𝑄 (𝐴 (𝑢' / G.u)) (𝑡 (t * G.u) * D.expAdUnit e)
      (𝑡 (t * 𝑢') * D.expAdUnit e) := by
  -- Here `a ≡ 1` modulo `B`, and `t λ` is a unit up to `B` and small factors.
  obtain ⟨unit, near⟩ := G.isUnitUpTo_and_congruent hl (above.mono (inf_le_inf_right _ Y.le))
  have congruent : v.abs ((𝑢' / G.u : ℂˣ) - 1) ≤ v.abs G.B := by simpa using near
  have size : v.IsUnitUpTo (N * G.B * N) (t * G.u : ℂˣ) := ht.isUnitUpTo.mul unit
  -- The second value is `a` times the first, so the congruence cancels this denominator.
  have second : t * 𝑢' = 𝑢' / G.u * (t * G.u) := by rw [mul_left_comm (𝑢' / G.u), div_mul_cancel]
  have off : l ≠ Λ.p := mt (·.symm.dvd.trans hl) G.not_dvd
  rw [second]
  exact Θ.isBoundedBlock_of_abs_sub_one_le common off hl congruent G.pos size he integral

/-- **The bound at the other places** (part 3). Let `p ∤ W`, and let the Galois image over `k`
preserve the lattices `λ ^ (-ν) 𝒪ⁿ ∩ 𝔢` (`latticeStabilizer`). Let the place `v` differ on the real
subfield of `Y.K` from the places `G.w l` of the congruence. Then `𝑄 (t λ) ^ ν A (t ς λ) ^ (-ν)` is
integral at `v` for all Galois conjugates `A` of `(ς λ / λ) ^ ν ∘ proj (𝔟 ρ)` (`IsBoundedBlock`). -/
theorem isBoundedBlock_graph_of_not_eqOn (not_dvd : ¬ Λ.p ∣ W)
    (keeps : T.galoisImage k y ≤ Θ.latticeStabilizer G.u)
    (far : l ∣ G.B → ¬ Set.EqOn (G.w l).abs v.abs ↑(Y.K ⊓ Complex.totallyReal)) :
    Λ.IsBoundedBlock k v 𝑄 (𝐴 (𝑢' / G.u)) (𝑡 (t * G.u)) (𝑡 (t * 𝑢')) := by
  -- Here `t` is nearly a unit. So is `λ` at all places over `p`, hence also `ς λ`.
  have t_unit : v.IsUnitUpTo N t := ht.isUnitUpTo_of_not_eqOn (far · ·.symm)
  have unit (l_eq : l = Λ.p) (w : PadicPlace l) : w.IsUnitUpTo N G.u := by
    subst l_eq
    exact G.isUnitaryOfSize.isUnitUpTo_of_not_eqOn (absurd · not_dvd)
  have unit' (l_eq : l = Λ.p) : v.IsUnitUpTo N 𝑢' := isUnitUpTo_twist.1 (unit l_eq (v.twist G.ς))
  -- The lattices of `ς λ` are preserved with those of `λ`, so part 3 applies.
  have keeps' : T.galoisImage k y ≤ Θ.latticeStabilizer 𝑢' :=
    keeps.trans (Θ.latticeStabilizer_le G.fixes)
  exact Θ.isBoundedBlock_of_le_latticeStabilizer common
    (le_inf keeps keeps') t_unit (unit · v) unit'

end

variable (Z : SplitQuadratic Y.K W) (agree : ∀ z ∈ G.K, Z.ς z = G.ς z)

include Θ ht agree in
/-- In the component `ς` the lattice of `t λ` is that of `t ς λ`, as `ς` fixes `t`. -/
theorem conj_valueMaps :
    conjMaps (Λ.valueMaps ν (t * G.u)) Z.ς ⟨l, v⟩ = 𝑡 (t * 𝑢') := by
  have image : (t * G.u).map Z.ς.toMonoidHom = t * 𝑢' :=
    Units.ext (by simp [Z.fixes _ ht.mem, agree _ G.isUnitaryOfSize.mem])
  exact image ▸ Θ.map_value fun z hz ↦ Z.fixes z (Y.le hz)

variable [NumberField Z.K] (contains : G.K ≤ Z.K) (den_dvd : D.den M ∣ N)

/-- The class of part 3: the projection onto the ideal `𝔟 ρ` followed by `a ^ ν`, where
`a = ς λ / λ`. As a map from the component `ς` of `𝔤 ⊗ F` to the first one (`ToralMark`) it is like
the graph of an isogeny between two factors. -/
abbrev graphMark : Λ.ToralMark ⟨Z.K ⊓ Complex.totallyReal, inf_le_right⟩ M :=
  have hu := G.isUnitaryOfSize
  have split := Y.le.trans Z.le
  { Z with
    apply_mem _ hz := ⟨Z.conj_mem hz.1, fun φ ↦ hz.2 (Z.ς.trans φ)⟩
    q := 𝑄, q_pos := pow_pos common.pos _, den_dvd := den_dvd.pow (by simp)
    A := 𝐴 (𝑢' / G.u)
    isToral := (Λ.isTorusAt.isToral_gradingCocharacter Θ.mem_torus Θ.graded
      Z.le_cmNumbers split (by simpa using contains (div_mem (G.conj_mem hu.mem) hu.mem))
      (by simp [hu.norm_map, hu.norm_eq])).mul
      (Λ.isTorusAt.isToral_proj_nonzeroDegreeIdeal Θ.ρ_mem split Θ.ρ_graded)
    exists_eq := ⟨_, gradingCocharacter_mem_autGroup Θ.graded, _, rfl⟩ }

/-- Put `a = ς λ / λ` and `A = a ^ ν ∘ proj (𝔟 ρ)` (`graphMark`). Let `τ r` bound the data of `A`
(`IsSmall`) and `log₂ d`, and let `a` be a root of a nonzero integer polynomial of degree at most
`τ r` and `ℓ¹`-norm at most `2 ^ τ r` (`smallPolyRoots`). Then, up to
agreement on `𝔢`, at most `τ (r + 10¹⁰)` lattices of denominator `d` are preserved by `𝑄` times all
Galois conjugates of `A` (`HasFewLattices`). -/
theorem hasFewLattices_graphMark {r d : ℕ}
    (sizes : (Θ.graphMark common Z contains den_dvd).IsSmall σ τ r k)
    (hd : d ∈ Set.Ioc 0 (2 ^ τ r)) (height : G.ς G.u / G.u ∈ Size.smallPolyRoots (τ r) ∅) :
    (Θ.graphMark common Z contains den_dvd).HasFewLattices k d (τ (r + 10 ^ 10)) 𝔢 := by
  -- The map `a ^ ν ∘ proj (𝔟 ρ)` has the values `1` and `a ≠ 1` on `𝔢`, which `ς` preserves.
  have stable : ∀ z ∈ 𝔢, Z.ς.symm ∘ z ∈ 𝔢 :=
    Θ.ringEquiv_comp_mem fun z hz ↦ Z.ς.symm_apply_eq.2 (Z.fixes z (Y.le hz)).symm
  let a := 𝑢' / G.u
  have a_eq : G.ς G.u / G.u = a := by simp [a]
  have a_ne : 1 ≠ (a : ℂ) := a_eq ▸ G.div_ne_one.symm
  rw [a_eq] at height
  -- So the count of lattices applies, with the two values at each place `w` off `p`.
  refine ToralLift.ToralMark.hasFewLattices sizes Λ.toIsEnvelope hd Θ.toIsSimpleIdeal stable
    height fun w (off : w.l ≠ Λ.p) ↦ ?_
  exact Θ.hasTwoValues off a_ne

include ht agree

/-- **The lattices of part 4.** Let `l ∣ B`, so that `a = ς λ / λ` is `1` modulo `B` at the place
`G.w l`, and put `μ = t λ`. There are `e` and `x` with `⁅x, e⁆ = e` such that `e` has a pole there
(`HasPoleAt`): in the lattice `μ ^ (-ν) 𝒪ⁿ` the norm of the part of `e` in `𝔢` is at least
`|N ^ 4 / B|` times that of `x`, and at the places that agree with `G.w l` on the real subfield
of `Y.K` the Galois conjugates of `graphMark` are bounded in each
lattice that arises from this one by `exp (r e)` with `r ∈ ℕ`. The loss `N ^ 4` is `N ^ 2` for the
norm of the part of `x` and `N ^ 2` for `|μ|`, which is `|B|` up to one factor `N` from each of `t`
and `λ`. -/
theorem exists_hasPoleAt (hl : l ∣ G.B) :
    ∃ e x, (Θ.graphMark common Z contains den_dvd).HasPoleAt k G.B (Λ.valueMaps ν (t * G.u)) 𝔢
      (N ^ 4) (Y.K ⊓ Complex.totallyReal) (G.w l) e x := by
  -- Take `e ∈ 𝔢` of norm one and degree `-1` for the image `x` of `ν`, so of degree `1` for `-x`.
  let w := G.w l
  have off : l ≠ Λ.p := mt (·.symm.dvd.trans hl) G.not_dvd
  obtain ⟨e, ⟨e_mem, degree⟩, e_ne, norm_eq, comp_eq⟩ := Θ.exists_supNorm_eq_one w off
  let x := Λ.transport w ν
  have lie_eq : ⁅-x, e⁆ = e := by simp [x, mem_degreePart.1 degree]
  -- In the first component the lattice is that of `g = μ ^ ν`, which divides `e` by `μ`.
  let μ := t * G.u
  let g := D.gradingCocharacter x μ
  have proj_e : D.proj 𝔢 *ᵥ e = e := Θ.nondegenerate.orthogonalProj_eq_self_iff.2 e_mem
  have image : w.abs.supNorm (g.1 *ᵥ D.proj 𝔢 *ᵥ e) = (w.abs μ)⁻¹ := by
    rw [proj_e, gradingCocharacter_mulVec (Θ.graded.actionAt w Λ.w) degree, supNorm_smul, norm_eq]
    simp
  -- The depth `B` divides `N² μ`, as it divides `N t` and `λ` is a unit up to `N`.
  have μ_pos : 0 < w.abs μ := w.abs.pos μ.ne_zero
  have unit : w.IsUnitUpTo N G.u := (G.isUnitUpTo_and_congruent hl (Set.eqOn_refl ..)).1
  have μ_le := calc w.abs N ^ 2 * w.abs (t * G.u)
    _ = w.abs N * w.abs t * (w.abs N * w.abs G.u) := by rw [sq, map_mul, mul_mul_mul_comm]
    _ ≤ w.abs G.B := by grw [ht.abs_le, unit.2, mul_inv_le_one, mul_one]
  -- So the image of `e` is larger than that of the bounded component of `-x` by `|N ^ 4 / B|`.
  have ratio := calc w.abs (N ^ 4 : ℕ) * w.abs.supNorm (g.1 *ᵥ D.proj 𝔢 *ᵥ -x)
    _ ≤ w.abs N ^ 4 * (w.abs N)⁻¹ ^ 2 := by
      grw [mulVec_neg, mulVec_neg, supNorm_neg, Θ.supNorm_value_mulVec_proj_le common off,
        Nat.cast_pow, map_pow]
    _ = w.abs N ^ 2 := by simp [field]
    _ ≤ w.abs G.B * (w.abs μ)⁻¹ := (le_mul_inv_iff₀ μ_pos).2 μ_le
    _ = w.abs G.B * w.abs.supNorm (g.1 *ᵥ D.proj 𝔢 *ᵥ e) := by rw [image]
  -- The multiples of `e` are integral, so the conjugates are bounded in their lattices.
  have integral (i : ℕ) : w.abs.supNorm ((i : ℂ) • e) ≤ 1 := by
    simp [supNorm_smul, norm_eq, abs_natCast_le_one]
  exact ⟨e, -x, {
    lie_eq, ratio
    isBoundedBlock i v ψ carries := by
      -- The map `ψ` takes `exp (i e)` to the exponential of `ψ (i e)`, which is integral at `v`.
      rw [Θ.conj_valueMaps ht Z agree, D.map_expAdUnit _ (D.isNilpotent_ad_smul lie_eq i)]
      exact Θ.isBoundedBlock_graph_of_eqOn ht common hl carries.eqOn
        (ringEquiv_comp_mem_complexSpan (smul_mem _ _ (Θ.le e_mem)) ψ)
        (by simpa [supNorm, carries.abs_eq, -smul_eq_mul] using integral i)
    comp_eq ψ carries := comp_eq ψ (Y.carries_base hl carries)
    ne_zero := proj_e.trans_ne e_ne
    e_mem := Θ.le e_mem
    e_le := norm_eq.trans_le (by simpa using w.inv_abs_le_of_dvd (one_dvd _) G.pos) }⟩

/-- **A deep congruence gives many lattices** (part 4). Let `p ∤ W`. Let the Galois image over `k`
preserve the lattices `λ ^ (-ν) 𝒪ⁿ ∩ 𝔢` (`latticeStabilizer`). If the Galois conjugates of
`a ^ ν ∘ proj (𝔟 ρ)` are bounded in at most `R` lattices of the denominator `𝑄 B W n! Bⁿ` that
differ on `𝔢` (`HasFewLattices`), then `B ≤ R N⁴`. The factor `n! Bⁿ` is for the exponentials. -/
theorem depth_le_of_hasFewLattices {R : ℕ} (not_dvd : ¬ Λ.p ∣ W)
    (keeps : T.galoisImage k y ≤ Θ.latticeStabilizer G.u)
    (few : (Θ.graphMark common Z contains den_dvd).HasFewLattices k
      (𝑄 * (G.B * W) * (n.factorial * G.B ^ n)) R 𝔢) :
    G.B ≤ R * N ^ 4 := by
  -- The number `μ = t λ` is a unit up to `N² B W`, so the lattice of `μ ^ ν` has the denominator
  -- `𝑄 B W`; one factor `N` of `𝑄` takes up the second `N`.
  have := Λ.isBoundedQuasiSplit.toIsCanonical
  have hu := G.isUnitaryOfSize
  let μ := t * G.u
  have norm_eq : ‖μ.1‖ = 1 := by simp [μ, ht.norm_eq, hu.norm_eq]
  have bounded (w : WithPrime) : w.v.abs.IsBoundedWithInverse
      (w.v.abs (𝑄 * (G.B * W) : ℕ))⁻¹ (Λ.valueMaps ν μ w) := by
    have size : w.v.IsUnitUpTo (N * G.B * (N * W)) μ := ht.isUnitUpTo.mul hu.isUnitUpTo
    rw [show N * G.B * (N * W) = N * (N * (G.B * W)) by ring] at size
    rw [show 𝑄 * (G.B * W) = N ^ 59 * (N * (G.B * W)) by ring]
    exact common.isBoundedWithInverse Θ.mem_torus Θ.graded size (by simp)
  let maps := Λ.valueMaps ν μ
  let mark := Θ.graphMark common Z contains den_dvd
  -- It bounds the conjugates: at the places of the congruence take `e = 0`, and elsewhere part 3
  -- applies.
  have block (w : WithPrime) :
      Λ.IsBoundedBlock k w.v 𝑄 mark.A (maps w) (conjMaps maps Z.ς w) := by
    obtain ⟨l, v⟩ := w
    rw [Θ.conj_valueMaps ht Z agree]
    by_cases above : l ∣ G.B ∧ Set.EqOn (G.w l).abs v.abs ↑(Y.K ⊓ Complex.totallyReal)
    · simpa only [expAdUnit_zero, mul_one] using! Θ.isBoundedBlock_graph_of_eqOn ht common above.1
        above.2 (zero_mem _) (by simp [supNorm])
    · exact Θ.isBoundedBlock_graph_of_not_eqOn ht common not_dvd keeps (not_and.1 above)
  -- Hence they are bounded in the Galois conjugates `μ ^ ν u` of the lattice; take `u = 1`.
  have toral : D.IsToral Λ.x (Z.K ⊓ Complex.totallyReal) (D.gradingCocharacter ν μ).1 :=
    Λ.isTorusAt.isToral_gradingCocharacter Θ.mem_torus Θ.graded Z.le_cmNumbers (Y.le.trans Z.le)
      (u_mem := mul_mem (Z.le ht.mem) (contains hu.mem)) norm_eq
  have lattice : mark.IsBoundedIn k (𝑄 * (G.B * W)) fun w ↦ maps w * w.v.actionAt 1 :=
    mark.isBoundedIn_valueMaps Λ.isAdapted Θ.mem_torus Θ.graded toral (one_mem _)
      (not_dvd := Λ.prime.out.not_dvd_mul G.not_dvd not_dvd) bounded block
  simp only [map_one, mul_one] at lattice
  -- The lattice has the pole `B` at the places of the congruence.
  have near (l) [Fact l.Prime] (hl : l ∣ G.B) :
      ∃ e x, mark.HasPoleAt k G.B maps 𝔢 (N ^ 4) (Y.K ⊓ Complex.totallyReal) (G.w l) e x :=
    Θ.exists_hasPoleAt ht common Z agree contains den_dvd hl
  -- So its images under the exponentials of the vectors `e` are at least `B / N⁴` lattices that
  -- bound the conjugates and differ on `𝔢`. The count runs over the places of the real subfield of
  -- `Y.K`, which `ς` fixes.
  have fixes : ∀ z ∈ Y.K ⊓ Complex.totallyReal, Z.ς z = z := fun z hz ↦ Z.fixes z hz.1
  exact few.le_of_hasPoleAt lattice Λ.isSemisimpleSubalgebra_complexSpan Θ.toIsSimpleIdeal
    G.not_dvd (pow_pos common.pos 4) (le := inf_le_inf_right _ Z.le) (fixes := fixes)
    fun l _ hl ↦ ⟨G.w l, near l hl⟩

end

/-- **Bound for the depth of the congruence.** Let `p ∤ W`. Let `λ` have the absolute value of `W`
at the chosen places and be congruent to its conjugate `ς λ` modulo `B` (`CongruentConjugate`). Let
the Galois image over `k` preserve the lattices `λ ^ (-ν) 𝒪ⁿ ∩ 𝔢` (`latticeStabilizer`). Let the
term `τ s`, which bounds the data of `Λ`, also bound those of `λ`, as well as `log₂ W`, `log₂ B` and
the number of divisors of `B`. Then `B ≤ τ (s + 10¹¹)`; the offset is not sharp. -/
theorem congruence_modulus_le (not_dvd : ¬ Λ.p ∣ W)
    (G : CongruentConjugate (D.splittingField Λ.𝔷) m W Λ.p)
    (keeps : T.galoisImage k y ≤ Θ.latticeStabilizer G.u) (field : G.K.IsSmallNumberField τ s)
    (factor : m ≤ τ s) (W_le : W ≤ 2 ^ τ s) (crude : G.B ≤ 2 ^ τ s)
    (divisors : G.B.divisors.card ≤ τ s) : G.B ≤ τ (s + 10 ^ 11) := by
  -- Choose small fields `Y.K ≤ Z.K` and a number `t ∈ Y.K` of the size of `B` up to a small `m'`.
  have hT := Λ.isBoundedQuasiSplit
  obtain ⟨Y, Z, contains, agree, small : Z.K.IsSmallNumberField τ (s + 60)⟩ :=
    G.exists_baseChange field ⟨G.pos, crude⟩ divisors
  have := small.numberField
  have small_Y : Y.K.IsSmallNumberField τ (s + 60) := small.of_le Z.le
  have := small_Y.numberField
  obtain ⟨m', m_le, t, ht : Y.IsUnitaryOfSize G.w m' t⟩ := Y.exists_isUnitaryOfSize (v := G.w)
  -- Choose a small common denominator `N` that `m'`, `m` and `den M` divide.
  have product : m' * m ≤ τ (s + 1000) := by small [small_Y.natAbs_discr_le]
  obtain ⟨N, N_le : N ≤ τ (s + 1051), m_dvd : m' * m ∣ N, den_dvd : D.den M ∣ N, common⟩ :=
    Λ.exists_den_dvd_isCommonDenominator (mul_pos ht.pos G.isUnitaryOfSize.pos) product
  -- Then the absolute values of `t` and `λ` are known up to `N`, as parts 3 and 4 ask; `G'` is `G`
  -- with `N` in place of `m`.
  replace ht : Y.IsUnitaryOfSize G.w N t := ht.of_dvd (dvd_of_mul_right_dvd m_dvd) common.pos
  let G' : CongruentConjugate _ N W Λ.p := { G with
    isUnitaryOfSize := G.isUnitaryOfSize.of_dvd (dvd_of_mul_left_dvd m_dvd) common.pos }
  -- The count of lattices needs three things to be small at one level, `s + 1080`. The first is the
  -- mark, with its field and its denominator `Q`.
  let mark := Θ.graphMark (G := G') common Z contains den_dvd
  let Q := N ^ 60
  have Q_le : Q ≤ τ (s + 1060) := by
    unfold Q
    small
  have sizes : mark.IsSmall σ τ (s + 1080) k := { Λ.toHasCrudeDenominator.mono le_self_add with
    isSmallNumberField := (small.of_le inf_le_left).mono (by omega)
    size_le := Λ.size_le.trans (τ.mono (by omega))
    q_le := Q_le.trans (τ.mono (by omega)) }
  -- The second is the number of digits of the denominator `d` of the lattices in use.
  let d := Q * (G.B * W) * (n.factorial * G.B ^ n)
  have d_pos : 0 < d := by positivity [G.size_pos, G.pos, common.pos]
  have d_le : d ≤ 2 ^ τ (s + 1080) := by
    unfold d
    small [hT.sizeLE_dim.dim_le]
  -- The third is the height of `ς λ / λ`.
  have height : G.ς G.u / G.u ∈ Size.smallPolyRoots (τ (s + 1068 + 12)) ∅ :=
    G.isUnitaryOfSize.div_mem_smallPolyRoots (field.mono le_self_add) (by small)
  -- So the conjugates of the mark are bounded in at most `τ j` lattices, but also in `B / N⁴`.
  obtain ⟨j, hj⟩ : ∃ j, s + 1080 + 10 ^ 10 = j := ⟨_, rfl⟩
  have few : mark.HasFewLattices k d (τ j) 𝔢 :=
    hj ▸ Θ.hasFewLattices_graphMark _ _ _ _ sizes ⟨d_pos, d_le⟩ height
  have power : N ^ 4 ≤ τ (s + 1060) := by small
  calc G.B ≤ τ j * N ^ 4 :=
      Θ.depth_le_of_hasFewLattices (G := G') ht common Z agree contains den_dvd not_dvd keeps few
    _ ≤ τ (j + 1) := τ.mul_le le_rfl (power.trans (τ.mono (by omega)))
    _ ≤ τ (s + 10 ^ 11) := τ.mono (by omega)

/-- Take the setting of `congruence_modulus_le`, but with no bound on `log₂ B` or on the number of
divisors of the depth `B`, and with the lattices preserved only over a field of definition `k'` of
`y`. If a term `τ i`, `i ≥ s`, bounds the degree of `k'`, the data of `λ` and `log₂ W`, then
`B ≤ τ (i + 10¹¹ + 100)`. -/
theorem congruence_modulus_le_of_le_latticeStabilizer (not_dvd : ¬ Λ.p ∣ W)
    (G : CongruentConjugate (D.splittingField Λ.𝔷) m W Λ.p) {k' i} (later : s ≤ i)
    (hy : T.DegreeHeightLE k' y (τ i)) (keeps : T.galoisImage k' y ≤ Θ.latticeStabilizer G.u)
    (field : G.K.IsSmallNumberField τ i) (factor : m ≤ τ i) (W_le : W ≤ 2 ^ τ i) :
    G.B ≤ τ (i + 10 ^ 11 + 100) := by
  -- By the divisor bound we may pass to a scale `υ`, with the exponents of `τ`, in which `B` has
  -- few digits and few divisors. All bounds by `τ i` hold for `υ i`.
  refine GrowthScale.le_of_forall_card_divisors_le_imp_le Λ.isBoundedQuasiSplit.dimAbsorbs_ack_four
    fun υ dim_eq (larger : τ i ≤ υ i) crude divisors ↦ ?_
  -- Regard `Λ` as a lift over `k'` with the bound `υ i`. Its Galois image keeps the lattices.
  let Λ' := Λ.ofLE dim_eq later (hy.mono larger) ((τ.mono later).trans larger)
  have Θ' : Λ'.IsParabolicDatum 𝔢 1 ν := { Θ with }
  have keeps' : T.galoisImage k' y ≤ Θ'.latticeStabilizer G.u := fun u hu ↦ ⟨hu, (keeps hu).2⟩
  exact Θ'.congruence_modulus_le not_dvd G keeps' (field.of_dim_eq dim_eq larger)
    (factor.trans larger) (by grw [W_le, larger]) crude divisors

variable {h} (hh : Λ.IsParabolicDatum 𝔢 (τ.dim (s + 10 ^ 3)) h) (modulus : Λ.IsModulus h ν W)
include Θ hh modulus

/-- **A modulus with few digits and few divisors is small.** Let Galois preserve the parabolic
subalgebra of `ν` modulo `W` (`IsModulus`), and let the bound `τ s` for the data of the lift also
bound `log₂ W` and the number of divisors of `W`; this gives a small imaginary quadratic field in
which the primes of `W` split. Then `W ≤ τ (s + 10¹²)`. The next theorem drops the two bounds. -/
theorem modulus_le_of_card_divisors_le (W_le : W ≤ 2 ^ τ s) (divisors : W.divisors.card ≤ τ s) :
    W ≤ τ (s + 10 ^ 12) := by
  -- A number `λ` of the size of `W` is congruent to its conjugate over the splitting field modulo
  -- some `B`, a power of which bounds `W`.
  have hT := Λ.isBoundedQuasiSplit
  obtain ⟨m, m_le : m ≤ τ (s + 241), G, field : G.K.IsSmallNumberField τ (s + 241), le_pow⟩ :=
    exists_congruentConjugate (p := Λ.p) (Λ.isSmallNumberField_splittingField hT Λ.size_le)
      Λ.isTorusAt.splittingField_le_cmNumbers ⟨modulus.pos, by small⟩ (by small)
  -- Over a field `k'` that is small at the level `i`, Galois keeps the lattice of `λ ^ ν` in `𝔢`.
  obtain ⟨i, hi⟩ : ∃ i, s + 10 ^ 11 = i := ⟨_, rfl⟩
  obtain ⟨k', hy, keeps⟩ :
      ∃ k', T.DegreeHeightLE k' y (τ i) ∧ T.galoisImage k' y ≤ Θ.latticeStabilizer G.u :=
    hi ▸ Θ.exists_galoisImage_le_latticeStabilizer hh modulus G.isUnitaryOfSize
      (field.mono (by omega)) (by small) W_le
  -- So `B` is small, and then `W`.
  have B_le : G.B ≤ τ (i + 10 ^ 11 + 100) :=
    Θ.congruence_modulus_le_of_le_latticeStabilizer modulus.not_dvd G (by omega) hy keeps
      (field.mono (by omega)) (m_le.trans (τ.mono (by omega)))
      (τ.le_two_pow_of_le_two_pow W_le (by omega))
  obtain ⟨j, hj⟩ : ∃ j, i + 10 ^ 11 + 100 = j := ⟨_, rfl⟩
  rw [hj] at B_le
  calc W ≤ τ (s + 241) * G.B ^ τ.dim (s + 241) := le_pow
    _ ≤ τ (j + 2) := τ.mul_le (τ.mono (by omega))
      (τ.pow_le_size_succ_of_le_dim B_le (τ.dim_mono (by omega)))
    _ ≤ τ (s + 10 ^ 12) := τ.mono (by omega)

/-- **A parabolic subalgebra is preserved only modulo small numbers.** Let `h` and `ν` be gradings
in the torus of `Λ`, with bounded degrees for `h` and the degrees `-1, 0, 1` for `ν`, and let
neither commute with the simple ideal `𝔢` (`IsParabolicDatum`). Let `W` be prime to `p`. At the
chosen place over each prime of `W` let the Galois conjugates of the grading `h` lie modulo `W` in
the degrees `≥ 0` of the grading `ν` (`IsModulus`). Then `W ≤ τ (s + 10¹² + 100)`, where `τ s`
bounds the data of the toral lift `Λ` of `y` (`AdaptedLift`), among them the degree and height of
`y`, the prime `p` and the denominators of `M` and of the lift. -/
theorem modulus_le : W ≤ τ (s + 10 ^ 12 + 100) := by
  -- By the divisor bound we may pass to a scale `υ` in which `W` has few digits and few divisors.
  have hT := Λ.isBoundedQuasiSplit
  refine GrowthScale.le_of_forall_card_divisors_le_imp_le hT.dimAbsorbs_ack_four
    fun υ dim_eq (larger : τ s ≤ υ s) ↦ ?_
  let Λ' := Λ.ofLE dim_eq le_rfl (Λ.degreeHeightLE.mono larger) larger
  exact modulus_le_of_card_divisors_le (Λ := Λ') { Θ with }
    { hh with graded := dim_eq ▸ hh.graded } { modulus with }

end IsParabolicDatum

end CongruenceTower.AdaptedLift

end HermitianDatum
