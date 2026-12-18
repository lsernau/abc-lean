import Lib.Curve.Divisor.LinearSystem
import Lib.Curve.PlaneModel.Degree
import Lib.StableReduction.Stability.Semistable

/-!
# The dualising sheaf of a semistable model

This file makes the logarithmic dualising sheaf `ω(T)` of a semistable model into a Cartier divisor.
Here `L / K` is a function field of one variable of genus `g`, `K` is algebraically closed with a
valuation ring `W`, `T` is a finite set of marked places, and `M` is a normal model over `W`.
Semistable means that `ω(T)` has a logarithmic generator `θ` at each closed point, an integral
multiple of some `du / u` at each valuation ring that contains the local ring
(`IsDualisingGeneratorAt`); nodal means semistable without marks. A branch is a point of a
normalised component of the special fibre.

By a computation of residues, the reduction of `θ` has simple poles on the branches through the
special points (nodes and marks) and no other zero or pole. So on each component `ω(T)` is the
canonical divisor plus these branches (`IsSemistable.dualisingDivisor`), of total degree
`2g - 2 + #T`. On a nodal model `f ↦ df / θ` preserves the local ring (`IsNodal.localDeriv_mem`),
and the residues of a section at a point add up to zero. By duality a divisor that is non-special
on the special fibre can then be lowered to one without cohomology
(`IsNodal.exists_le_without_cohomology`), and Mittag-Leffler
problems are solvable if the degree exceeds that of `ω` on every component
(`IsNodal.exists_mem_sections_prescribed_mod`). This is used for stable reduction
(`Stability.Existence`), for residue discs (`Stability.Disc`) and in `Charts.Coordinates`.

Reference: Deligne, Mumford, The irreducibility of the space of curves of given genus, 1969, §1;
Mumford, Stability of projective varieties, proof of Thm 5.10; Knudsen 1983; Temkin 2010, Thm 1.1.
-/

open IsLocalRing Module FunctionField WithZero

noncomputable section

namespace Curve

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K}
  [Field L] [Algebra K L] [IsFunctionField K L]
  {b : Branch W L} {V : ConstantReduction W L} {θ η ω : Ω[L⁄K]} {x y f : L} {n : ℕ}

open ConstantReduction

/-! ### The Cartier divisor `ω(T)` -/

namespace Model

variable (M : Model W L) {T : Finset (Place K L)}

/-- The derivation `f ↦ df / θ` of `L / K`, where `θ` is the chosen generator at `p` of the
dualising sheaf without marks. At a smooth point with coordinate `u` it is a unit times `d/du`. -/
def localDeriv (p : Subalgebra W L) : Derivation K L L := dualVectorField (M.dualisingForm ∅ p)

variable {M}

namespace IsDualisingGeneratorAt

variable (hθ : M.IsDualisingGeneratorAt T (M.point b) θ)
include hθ

/-- The ratio of two generators of `ω(T)` at a closed point is a unit of the local ring. -/
theorem isUnitIn_formRatio (hω : M.IsDualisingGeneratorAt T (M.point b) ω) :
    IsUnitIn (M.point b) (formRatio θ ω) :=
  ⟨(formRatio_eq_zero_iff hω.ne_zero).not.2 hθ.ne_zero,
    hω.formRatio_mem (hθ.isDualisingSectionAt le_rfl),
    inv_formRatio hθ.ne_zero hω.ne_zero ▸ hθ.formRatio_mem (hω.isDualisingSectionAt le_rfl)⟩

/-- Let `θ` generate `ω(T)` at the point under the branch `b`, and let `x` reduce to a uniformiser
at `b`. Then the order at `b` of the reduction of `dx / θ` is minus that of the reduction of `θ`. -/
theorem redValuation_formRatio (hb : b.1 ∈ M.components) (hx : b.ord x = 1) :
    b.redValuation (formRatio (diff K x) θ) = exp (b.2.ordForm (b.1.redForm θ)) := by
  have separating := b.isSeparating_red hx
  rw [b.redValuation_formRatio (hθ.formNorm_eq_one_of_mem ⟨hb, rfl⟩) separating.formNorm_diff,
    redForm_diff separating.mem_ring, b.2.ordForm_diff_of_ord_eq_one hx, sub_zero]

open Classical in
/-- **The reduction of a generator of `ω(T)`** at the point under a branch `b` has a simple pole at
`b` if the point is special (a node or marked), and neither a zero nor a pole otherwise. -/
theorem ordForm_redForm (hb : b.1 ∈ M.components) :
    b.2.ordForm (b.1.redForm θ) = if M.point b ∈ M.specialPoints T then -1 else 0 := by
  split_ifs with special
  · -- A form with a residue has a pole.
    have pole : ¬0 ≤ b.2.ordForm (b.1.redForm θ) :=
      mt b.2.res_eq_zero_of_ordForm_nonneg (hθ.res_ne_zero hb special)
    exact le_antisymm (by omega) (hθ.isIntegralLogForm _ (point_subset_ring b)).neg_one_le_ordForm
  -- For the coordinate `u` of the disc the form `du` generates too, so `du / θ` is a unit.
  obtain ⟨u, _, disc, -⟩ := hθ.sectionsHaveSimplePoles.exists_isResidueDisc hb (mt .inl special)
  have unit : IsUnitIn (M.point b) (formRatio (diff K u) θ) :=
    (disc.isDualisingGeneratorAt (mt .inr special)).isUnitIn_formRatio hθ
  have one : b.redValuation (formRatio (diff K u) θ) = exp 0 :=
    b.valuation_eq_one_iff.1 (unit.valuation_eq_one (point_subset_ring b))
  rwa [hθ.redValuation_formRatio hb disc.simple, exp_inj] at one

omit hθ in
/-- The point under a branch is a node if and only if a generator of `ω` has a simple pole there. -/
theorem mem_nodes_iff (hθ : M.IsDualisingGeneratorAt ∅ (M.point b) θ) (hb : b.1 ∈ M.components) :
    M.point b ∈ M.nodes ↔ b.2.ordForm (b.1.redForm θ) = -1 := by
  simp [hθ.ordForm_redForm hb]

end IsDualisingGeneratorAt

namespace IsSemistable

variable (hM : M.IsSemistable T)
include hM

variable (hf : M.IsSeparatingOnComponents f)
include hf

/-- The logarithmic dualising sheaf `ω(T)` of a semistable model as a Cartier divisor. Fix `f` whose
reduction has `df̄ ≠ 0` on every component; a function `s` then stands for the form `s df`. The
local generator at a point is `θ / df`, where `θ` is the chosen generator of `ω(T)` there. On the
generic fibre the divisor is `div df + T`. On a component it is `div df̄` plus the branches
through special points. -/
@[simps gen generic]
def dualisingDivisor : M.CartierDivisor where
  gen p := formRatio (M.dualisingForm T p) (diff K f)
  generic := divForm (diff K f) + .ofSet T
  special V := divForm (diff _ (V.red f)) + .ofSet {P | M.point ⟨V, P⟩ ∈ M.specialPoints T}
  valuation_gen_sp Q := by
    have hθ := hM.isDualisingGeneratorAt_sp Q
    rw [Q.valuation_formRatio hθ.ne_zero hf.diff_ne_zero, hθ.ordForm_eq Q (sp_subset_ring Q)]
    simp
  redValuation_gen b hb := by
    -- The reduction of `θ / df` is the ratio of the reductions of `θ` and `df`.
    classical
    have hθ := hM.isDualisingGeneratorAt_dualisingForm b
    rw [b.redValuation_formRatio (hf _ hb).formNorm_diff (hθ.formNorm_eq_one_of_mem ⟨hb, rfl⟩),
      redForm_diff (hf _ hb).mem_ring, hθ.ordForm_redForm hb]
    simp [Divisor.ofSet_apply (finite_setOf_point_mem (M.finite_specialPoints T) hb),
      sub_eq_add_neg, neg_ite]

/-- The coefficient of `y ωⁿ` against `θⁿ`, for the chosen generator `θ` of `ω(T)` at a point, is
its coefficient against `(df)ⁿ` divided by the local generator of `n` times `dualisingDivisor`. -/
theorem mul_formRatio_pow_eq_div_gen :
    y * formRatio ω (M.dualisingForm T (M.point b)) ^ n =
      y * formRatio ω (diff K f) ^ n / ((n : ℤ) • hM.dualisingDivisor hf).gen (M.point b) := by
  rw [CartierDivisor.smul_gen, zpow_natCast, mul_div_assoc, ← div_pow, dualisingDivisor_gen,
    div_eq_mul_inv,
    inv_formRatio (hM.isDualisingGeneratorAt_dualisingForm b).ne_zero hf.diff_ne_zero,
    formRatio_mul_formRatio hf.diff_ne_zero]

/-- The degree of `ω(T)` on a component `V` is `M.logDegree T V`, that is, `2 g(V) - 2` plus the
number of branches of `V` through special points. -/
theorem deg_dualisingDivisor_special (hV : V ∈ M.components) :
    ((hM.dualisingDivisor hf).special V).deg = M.logDegree T V := by
  simp [dualisingDivisor, logDegree, deg_divForm (hf V hV).diff_ne_zero,
    Divisor.deg_ofSet (finite_setOf_point_mem (M.finite_specialPoints T) hV)]

omit hf in
/-- The degrees of `ω(T)` on the components of a semistable model add up to `2g - 2 + #T`. -/
theorem sum_logDegree : ∑ V ∈ M.components, M.logDegree T V = 2 * genus K L - 2 + T.card := by
  obtain ⟨f, hf⟩ := M.exists_isSeparatingOnComponents
  rw [← Finset.sum_congr rfl fun V ↦
    hM.deg_dualisingDivisor_special hf, ← CartierDivisor.deg_generic]
  simp [deg_divForm hf.diff_ne_zero, Divisor.deg_ofSet]

omit hf in
/-- Let the dualising sheaf with poles along `T` have degree at most zero on the component `V`. Let
the form `y ωⁿ` have norm one on `V`, that is, no zero or pole along it. If it is a regular multiple
of `θⁿ` for each generator `θ` of the sheaf at each point of `V`, then it is a unit multiple. -/
theorem isUnitIn_of_logDegree_nonpos (hV : V ∈ M.components) (nonpos : M.logDegree T V ≤ 0)
    (regular : ∀ P θ, M.IsDualisingGeneratorAt T (M.point ⟨V, P⟩) θ →
      y * formRatio ω θ ^ n ∈ M.point ⟨V, P⟩)
    (one : V.norm y * V.formNorm ω ^ n = 1) {P}
    (hθ : M.IsDualisingGeneratorAt T (M.point ⟨V, P⟩) θ) :
    IsUnitIn (M.point ⟨V, P⟩) (y * formRatio ω θ ^ n) := by
  -- The function `s = y (ω / df)ⁿ` is a section of the Cartier divisor `D` of `ω(T)ⁿ` along `V`.
  -- Its reduction is not zero, so it has no zero, as the degree is at most zero.
  obtain ⟨f, hf⟩ := M.exists_isSeparatingOnComponents
  let D := (n : ℤ) • hM.dualisingDivisor hf
  let s := y * formRatio ω (diff K f) ^ n
  have degree : (D.special V).deg ≤ 0 := by
    simpa [D, hM.deg_dualisingDivisor_special hf hV] using
      mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg nonpos
  have unit : IsUnitIn V.ring s := by
    rw [← norm_eq_one_iff, map_mul, map_pow, norm_formRatio (hf V hV).formNorm_diff, one]
  have chosen (P) := hM.isDualisingGeneratorAt_dualisingForm ⟨V, P⟩
  have mem (P) : s / D.gen (M.point ⟨V, P⟩) ∈ M.point ⟨V, P⟩ := by
    simpa only [hM.mul_formRatio_pow_eq_div_gen hf] using regular P _ (chosen P)
  have generates := D.isUnitIn_div_gen_of_deg_nonpos hV degree mem unit P
  -- The generator of `D` comes from the chosen form, which differs from `θ` by a unit.
  rw [← hM.mul_formRatio_pow_eq_div_gen hf] at generates
  simpa only [mul_assoc, ← mul_pow, formRatio_mul_formRatio (chosen P).ne_zero] using
    generates.mul (((chosen P).isUnitIn_formRatio hθ).pow n)

end IsSemistable

/-- A stable model without marks of a curve of genus `g` has at most `3 (2 g - 2)` nodes. -/
theorem IsStable.ncard_nodes_le (hM : M.IsStable ∅) :
    (M.nodes.ncard : ℤ) ≤ 3 * (2 * genus K L - 2) := by
  -- A component `V` on which `ω` has degree `d ≥ 1` has at most `d + 2 ≤ 3 d` branches through
  -- nodes, and the degrees add up to `2 g - 2`.
  let S (V) := {P | M.point ⟨V, P⟩ ∈ M.nodes}
  have cover : M.nodes = ⋃ V ∈ M.components, (M.point ⟨V, ·⟩) '' S V := by
    refine Set.Subset.antisymm (fun p node ↦ ?_) (by simp [S, Set.preimage])
    obtain ⟨c, hc, rfl⟩ := node.nonempty
    exact Set.mem_biUnion hc ⟨c.2, node, rfl⟩
  have few (V) (hV : V ∈ M.components) :
      (((M.point ⟨V, ·⟩) '' S V).ncard : ℤ) ≤ 3 * M.logDegree ∅ V := by
    have pos := hM.logDegree_pos V hV
    grw [Set.ncard_image_le (finite_setOf_point_mem M.finite_nodes hV)]
    rw [logDegree, specialPoints_empty] at pos ⊢
    omega
  grw [cover, Finset.set_ncard_biUnion_le, Nat.cast_sum, Finset.sum_le_sum few, ← Finset.mul_sum,
    hM.sum_logDegree]
  simp

/-! ### Nodal models: the derivation `d / θ` and interpolation -/

namespace IsNodal

variable (hM : M.IsNodal)
include hM

/-- Let `θ` be the chosen generator at the specialisation of a place `Q`. If `dx ≠ 0`, then the
function `dx / θ` has the same order at `Q` as the form `dx`. -/
theorem valuation_localDeriv (dx_ne : diff K x ≠ 0) (Q : Place K L) :
    Q.1 (M.localDeriv (M.sp Q) x) = exp (-Q.ordForm (diff K x)) := by
  have hθ := hM.isDualisingGeneratorAt_sp Q
  simp [localDeriv, dualVectorField_apply, Q.valuation_formRatio dx_ne hθ.ne_zero,
    hθ.ordForm_eq Q (sp_subset_ring Q)]

/-- On a nodal model the derivation `a ↦ da / θ` at a closed point maps the local ring into
itself. -/
theorem localDeriv_mem {p} (hp : (M.branchesAt p).Nonempty) {a : L} (ha : a ∈ p) :
    M.localDeriv p a ∈ p := by
  obtain ⟨b, -, rfl⟩ := hp
  exact (hM.isDualisingGeneratorAt_dualisingForm b).formRatio_mem
    { formNorm_le_one _ _ on := formNorm_diff_le_one (on ha)
      le_ordForm Q hQ := by simpa using Q.ordForm_diff_nonneg (hQ ha) }

open Classical in
/-- Let `x` reduce to a uniformiser at a branch of a nodal model. Then the reduction of `dx / θ` has
a simple zero at the branch if its point is a node, and is a unit there if its point is smooth. -/
theorem redValuation_localDeriv (hb : b.1 ∈ M.components) (hx : b.ord x = 1) :
    b.redValuation (M.localDeriv (M.point b) x) =
      exp (if M.point b ∈ M.nodes then -1 else 0) := by
  have hθ := hM.isDualisingGeneratorAt_dualisingForm b
  rw [localDeriv, dualVectorField_apply, hθ.redValuation_formRatio hb hx, hθ.ordForm_redForm hb,
    specialPoints_empty]

/-- At each point of a nodal model the residues of a section of the dualising sheaf on the branches
add up to zero. -/
theorem residueAt_redForm (hb : b.1 ∈ M.components) (hη : M.IsDualisingSectionAt ∅ (M.point b) η) :
    M.residueAt (M.point b) (·.redForm η) = 0 := by
  -- The residues are proportional to those of a generator.
  obtain ⟨θ, hθ⟩ := hM.exists_isDualisingGeneratorAt b hb
  rw [residueAt_apply]
  by_cases node : M.point b ∈ M.nodes
  · -- At a node there is a generator `ω` with the residues `1` and `-1`.
    obtain ⟨c, hc, ne⟩ := node.exists_ne b
    obtain ⟨ω, hω, residue⟩ := exists_isDualisingSectionAt_res_eq (T := ∅) hb hc (.inr ne)
    have generates := hθ.of_res_ne_zero hb hω (by simp [residue b ⟨hb, rfl⟩])
    rw [hM.branchesAt_eq hb hc ne, finsum_mem_pair ne.symm, generates.res_redForm hη ⟨hb, rfl⟩,
      generates.res_redForm hη hc]
    simp [residue b ⟨hb, rfl⟩, residue c hc, ne]
  · rw [branchesAt_eq_singleton hb node, finsum_mem_singleton, hθ.res_redForm hη ⟨hb, rfl⟩,
      b.2.res_eq_zero_of_ordForm_nonneg (by simp [hθ.ordForm_redForm hb, node]), mul_zero]

/-- **Sections of `D` and of `div df - D` pair to zero** on a nodal model. Let `f` have `df̄ ≠ 0` on
every component. Let the family `x` of functions on the components be the reduction of a local
section of `D` at the point `p`. Then the residues of `x y df` on the branches through `p` add up to
zero for every local section `y` of `div df - D`. This is the hypothesis of the duality theorems of
`Models.Duality`. -/
theorem isOrthogonalAt_of_isReductionOfSectionAt (hf : M.IsSeparatingOnComponents f)
    {D : Divisor K L} {x : ∀ V : ConstantReduction W L, V.Residue} {p : Subalgebra W L}
    (hx : M.IsReductionOfSectionAt D p x) :
    M.IsOrthogonalAt (divForm (diff K f) - D) f x p := fun y hy ↦ by
  -- Let `s` lift `x`. The form `y s df` is a section of the dualising sheaf.
  obtain empty | ⟨b, hb, rfl⟩ := (M.branchesAt p).eq_empty_or_nonempty
  · simp [residueAt_apply, empty]
  obtain ⟨s, hs, red_eq⟩ := hx
  have product : M.IsDualisingSectionAt ∅ (M.point b) ((y * s) • diff K f) :=
    IsLocalSection.isDualisingSectionAt hf (by simpa using hy.mul hs)
  refine (residueAt_congr fun c hc ↦ ?_).trans (hM.residueAt_redForm hb product)
  rw [redForm_smul_diff ((hy.mul hs).integral c hc) (hf _ hc.1).mem_ring,
    c.1.red.map_mul (hy.integral c hc) (hs.integral c hc), red_eq c hc, mul_smul]

/-- **A non-special divisor can be lowered until `H⁰` vanishes too.** On a nodal model let `f` have
`df̄ ≠ 0` on every component, and let `div df - D` have no nonzero section on the special fibre.
Then some `N ≤ D` has no `H¹` on the generic fibre and no nonzero section on the special fibre, and
agrees with `D` at the places that specialise to nodes. -/
theorem exists_le_without_cohomology (hf : M.IsSeparatingOnComponents f) {D : Divisor K L}
    (hD : M.HasNoFibreSection (divForm (diff K f) - D)) :
    ∃ N ≤ D, N.approximable = ⊤ ∧ M.HasNoFibreSection N ∧ ∀ Q, M.sp Q ∈ M.nodes → N Q = D Q := by
  -- Subtract the places `Q i` of a Lagrange basis of `L(D)`. They are centres of residue discs, so
  -- they do not lie above nodes.
  classical
  obtain ⟨e, Q, b, a, he, disc⟩ := hf.exists_isLagrangeBasis D
  let Z (i) : Divisor K L := .single (Q i) 1
  let N := D - ∑ i, Z i
  have le (i) : N ≤ D - Z i := sub_le_sub_left (Finset.single_le_sum (by simp [Z]) (by simp)) D
  have N_le : N ≤ D := sub_le_self _ (Finset.sum_nonneg (by simp [Z]))
  have no_section : M.HasNoFibreSection N := fun x hx V hV ↦ by
    -- A section vanishes below the `Q i`, so its Lagrange interpolation is zero.
    have orthogonal (p) : M.IsOrthogonalAt (divForm (diff K f) - D) f x p :=
      hM.isOrthogonalAt_of_isReductionOfSectionAt hf ((hx p).mono fun P _ ↦ N_le P)
    have zero (i) : (b i).2.1 (x (b i).1) < 1 := by
      have near : M.IsReductionOfSectionAt (-Z i) (M.point (b i)) x :=
        (hx _).mono fun P hP ↦ by
          simpa [he.apply_eq_zero i P (hP.trans (disc i).sp_eq.symm)] using le i P
      exact near.valuation_lt_one (disc i).mem_components (disc i).sp_eq
    have coefficient (i) : M.pairingAt f x (M.point (b i)) (f - algebraMap W L (a i))⁻¹ = 0 :=
      ((disc i).pairingAt_inv (zero i).le).trans ((b i).2.value_eq_zero (zero i))
    rw [hD.eq_sum_pairingAt_smul_red hf orthogonal disc he hV]
    simp [coefficient]
  -- By Riemann–Roch `ℓ(K - N) = 0`, as `ℓ(K - D) = 0`, `ℓ(N) = 0` and `deg N = deg D - ℓ(D)`.
  have degree : N.deg = D.deg - D.ell := by simp [N, Z, Place.deg_eq_one]
  have nonspecial : (divForm (diff K f) - N).ell = 0 := by
    grind [riemann_roch hf.diff_ne_zero D, riemann_roch hf.diff_ne_zero N,
      Divisor.ell_eq_zero_iff.2 hD.sections_eq_bot,
      Divisor.ell_eq_zero_iff.2 no_section.sections_eq_bot]
  refine ⟨N, N_le, (Divisor.approximable_eq_top_iff hf.diff_ne_zero).2 nonspecial, no_section,
    fun P mem ↦ ?_⟩
  simp [N, Z, (disc _).ne_of_sp_ne (ne_of_mem_of_not_mem mem (disc _).smooth)]

/-- On a nodal model, let the degree of a Cartier divisor `D` exceed that of the dualising sheaf on
every component, and let `f` have `df̄ ≠ 0` on every component. Then `div df - D` has no nonzero
section on the special fibre. -/
theorem hasNoFibreSection_sub_of_lt_deg (hf : M.IsSeparatingOnComponents f) {D : M.CartierDivisor}
    (lt : ∀ V ∈ M.components, M.logDegree ∅ V < (D.special V).deg) :
    M.HasNoFibreSection (divForm (diff K f) - D.generic) := by
  have none := (hM.dualisingDivisor hf + (-1 : ℤ) • D).hasNoFibreSection_of_deg_neg fun V hV ↦ by
    simpa [hM.deg_dualisingDivisor_special hf hV] using lt V hV
  simpa [sub_eq_add_neg] using none

/-- **Mittag-Leffler.** On a nodal model let `J` be an ideal sheaf, given as a Cartier divisor with
regular local generators, and let the degree of `D + J` exceed that of the dualising sheaf on every
component. Let `t p` be regular at `p`. Then `D` has a global section whose quotient by the local
generator of `D` is congruent to `t p` modulo `J` at every closed point `p`. -/
theorem exists_mem_sections_prescribed_mod {D J : M.CartierDivisor} {t : Subalgebra W L → L}
    (large : ∀ V ∈ M.components, M.logDegree ∅ V < ((D + J).special V).deg)
    (ideal : ∀ p, J.gen p ∈ p) (regular : ∀ p, t p ∈ p) :
    ∃ x ∈ M.sections D.generic, ∀ p, (M.branchesAt p).Nonempty →
      ∃ r ∈ p, x / D.gen p = t p + r * J.gen p := by
  -- On the generic fibre approximate the local sections `u p` of `D` modulo a divisor `N ≤ D + J`
  -- without `H⁰` and `H¹`.
  obtain ⟨f, hf⟩ := M.exists_isSeparatingOnComponents
  obtain ⟨N, le : N ≤ (D + J).generic, top : N.approximable = ⊤, hN : M.HasNoFibreSection N, -⟩ :=
    hM.exists_le_without_cohomology hf (hM.hasNoFibreSection_sub_of_lt_deg hf large)
  let u (p) := t p * D.gen p
  have bounded (Q : Place K L) : Q.1 (u (M.sp Q)) ≤ exp (D.generic Q) := by
    grw [map_mul, D.valuation_gen_sp,
      Q.mem_ring_iff.1 (sp_subset_ring Q (regular (M.sp Q))), one_mul]
  -- The `u p` have no vertical pole. So `x - u p` is a local section of `N`, hence of `D + J`.
  have u_mem (p b) (hb : b ∈ M.branchesAt p) : u p ∈ b.1.ring := by
    obtain ⟨hb, rfl⟩ := hb
    exact mul_mem (point_subset_component b (regular _)) (D.isUnitIn_gen hb).mem
  obtain ⟨x, -, near : ∀ p, M.IsLocalSection N p (x - u p)⟩ := hN.exists_isLocalSection_sub
    (α := ⟨_, D.generic.mem_repartitions bounded⟩) (top.ge trivial) (fun _ ↦ rfl) u_mem
  have congruent (p) (hp : (M.branchesAt p).Nonempty) :
      ∃ r ∈ p, x / D.gen p = t p + r * J.gen p := by
    obtain ⟨b, hb, rfl⟩ := hp
    refine ⟨(x - u (M.point b)) / (D + J).gen (M.point b),
      (D + J).div_gen_mem_point_iff.2 ((near _).mono fun Q _ ↦ le Q), ?_⟩
    simp only [u, CartierDivisor.add_gen]
    field [(D.isUnitIn_gen hb).ne_zero, (J.isUnitIn_gen hb).ne_zero]
  refine ⟨x, D.mem_sections_iff.2 fun b hb ↦ ?_, congruent⟩
  obtain ⟨r, mem, eq⟩ := congruent _ ⟨b, hb, rfl⟩
  exact eq ▸ add_mem (regular _) (mul_mem mem (ideal _))

end IsNodal

end Model

end Curve
