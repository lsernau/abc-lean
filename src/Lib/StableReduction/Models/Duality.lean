import Lib.StableReduction.Models.Connected

/-!
# Duality on the special fibre of a model

This file lifts functions from the special fibre of a model of a curve. `L / K` is a function field
in one variable, `K` is algebraically closed, and `M` is a normal model of `L / K` over a valuation
ring `W` of `K`, with residue field `κ`. Further `D` is a divisor of `L / K`, and `f` is a function
whose reductions have non-zero differential on all components. The letter `x` denotes a family of
functions, one on each component. In a product such as `x y df` the members `y` and `f` of `L` stand
for their reductions.

Let `div df - D` have no nonzero section on the special fibre, and at each closed point let `x y df`
have residue sum zero for all local sections `y` of `div df - D`. A linear relation between the
values of `L(D)` at general places lists the residues of a differential with at most simple poles
there. This differential is integral, so by the residue theorem on the components `x` satisfies the
relation. Hence `x` is its own Lagrange interpolation
(`HasNoFibreSection.eq_sum_pairingAt_smul_red`) and lifts to `L(D)`
(`HasNoFibreSection.exists_red_eq_of_isOrthogonalAt`). The formula is used in `Stability.Dualising`,
and a local form of the lifting (`isReductionOfSectionAt_of_isOrthogonalAt`) in
`Stability.LogCanonical`.

Reference: Serre, Groupes algébriques et corps de classes, 1959; Liu, Algebraic Geometry and
Arithmetic Curves, 2002; for values and residues as orthogonal complements, Stichtenoth, Algebraic
Function Fields and Codes, 1993, Thm II.2.8.
-/

open IsLocalRing Module WithZero ValuationSubring

noncomputable section

namespace Curve.Model

open Repartition ConstantReduction

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K} [Field L] [Algebra K L]
  [IsFunctionField K L] {M : Model W L} {D : Divisor K L} {p : Subalgebra W L} {f : L}
  {b : Branch W L} {Q : Place K L} {x : ∀ V : ConstantReduction W L, V.Residue}
  {ξ : ∀ V : ConstantReduction W L, Ω[V.Residue⁄ResidueField W]}

local notation "κ" => ResidueField W

/-! ### Residues on the special fibre -/

variable (M) in
/-- The residue at the point `p`: for a family `ξ` of differentials on the components, the sum of
the residues of `ξ` at the branches through `p`. -/
def residueAt (p : Subalgebra W L) : (∀ V : ConstantReduction W L, Ω[V.Residue⁄κ]) →ₗ[κ] κ :=
  ∑ b ∈ (M.finite_branchesAt p).toFinset, b.2.res ∘ₗ .proj b.1

theorem residueAt_apply : M.residueAt p ξ = ∑ᶠ b ∈ M.branchesAt p, b.2.res (ξ b.1) := by
  simp [residueAt, finsum_mem_eq_finite_toFinset_sum _ (M.finite_branchesAt p)]

/-- The residue at `p` depends only on the differentials on the components through `p`. -/
theorem residueAt_congr {ξ'} (eq : ∀ b ∈ M.branchesAt p, ξ b.1 = ξ' b.1) :
    M.residueAt p ξ = M.residueAt p ξ' := by
  simp +contextual [residueAt_apply, eq]

variable (M ξ) in
/-- **The residue theorem** on the special fibre: the residues of `ξ` at all points add up to
zero. -/
theorem finsum_residueAt : ∑ᶠ q, M.residueAt q ξ = 0 := by
  -- Group the finitely many branches with a residue by points, then by components.
  classical
  let poles := M.components.sigma fun V ↦ (Place.finite_support_res (ξ V)).toFinset
  have fibre (q) : M.residueAt q ξ = ∑ b ∈ poles with M.point b = q, b.2.res (ξ b.1) :=
    residueAt_apply.trans <| finsum_mem_eq_sum_of_inter_support_eq _ <| Set.ext <| by
      simp +contextual [poles, branchesAt, iff_def]
  rw [finsum_congr fibre, finsum_sum_filter M.point, Finset.sum_sigma]
  exact Finset.sum_eq_zero fun V _ ↦ (finsum_eq_sum _ _).symm.trans (finsum_res_eq_zero (ξ V))

/-! ### Duality -/

variable (M f x) in
/-- The residue pairing at the closed point `p` of a family `x` of functions, one on each component,
with a function `y`: the sum of the residues of `x y df`, with `y` and `f` reduced, at the branches
through `p`. -/
abbrev pairingAt (p : Subalgebra W L) (y : L) : κ :=
  M.residueAt p fun V ↦ V.red y • x V • diff κ (V.red f)

variable (M D f x) in
/-- A family `x` of functions, one on each component, is orthogonal to `D` at the closed point `p`:
its residue pairing with each local section of `D` at `p` is zero. -/
def IsOrthogonalAt (p : Subalgebra W L) : Prop :=
  ∀ y, M.IsLocalSection D p y → M.pairingAt f x p y = 0

section Cauchy

variable {a : W} (h : M.IsResidueDisc b (f - algebraMap W L a) Q)
include h

/-- **Cauchy's formula** on a residue disc with the coordinate `f - a`: if `D` is zero on the disc
and `s ∈ L(D)`, the residues of `s df / (f - a)` there add up to the value of `s` at the centre. -/
theorem IsResidueDisc.finsum_res_smul_inv_smul_diff (off : ∀ P, M.sp P = M.sp Q → D P = 0) {s : L}
    (hs : s ∈ D.sections) :
    ∑ᶠ P ∈ {P | M.sp P = M.point b}, P.res (s • (f - algebraMap W L a)⁻¹ • diff K f) =
      Q.value s := by
  have term (P) (hP : M.sp P = M.point b) : P.res (s • (f - algebraMap W L a)⁻¹ • diff K f) =
      P.value s * Finsupp.single Q (1 : ℤ) P := by
    have regular : P.1 s ≤ 1 := by simpa [off P (hP.trans h.sp_eq.symm)] using hs P
    rw [← h.ord_eq_single P hP, ← P.res_smul_inv_smul_diff regular, diff_sub_algebraMap]
  rw [finsum_eq_single _ Q (by simp +contextual [term])]
  simp [term, h.sp_eq]

/-- Cauchy's formula on the special fibre: if `x` is regular at the point under a residue disc with
the coordinate `f - a`, the residue of `x df / (f - a)` there is the value of `x`. -/
theorem IsResidueDisc.pairingAt_inv (regular : b.2.1 (x b.1) ≤ 1) :
    M.pairingAt f x (M.point b) (f - algebraMap W L a)⁻¹ = b.2.value (x b.1) := by
  -- Only `b` passes through the point, and the reduction `u` of `f - a` has a simple zero at `b`.
  have mem : f ∈ b.1.ring := by simpa using add_mem h.isUnitIn.mem (b.1.liesOver.algebraMap_mem a)
  let u := b.1.red (f - algebraMap W L a)
  have diff_eq : diff κ u = diff κ (b.1.red f) := by
    simp only [u, red_sub_algebraMap mem, diff_sub_algebraMap]
  calc _ = b.2.res (x b.1 • u⁻¹ • diff κ u) := by
        simp [residueAt_apply, h.branchesAt_eq, red_inv, smul_comm (x _), diff_eq, u]
    _ = b.2.value (x b.1) * b.2.ord u := b.2.res_smul_inv_smul_diff regular u
    _ = b.2.value (x b.1) := by simp [show b.2.ord u = 1 from h.simple]

end Cauchy

variable (hf : M.IsSeparatingOnComponents f)
include hf

variable (D) in
/-- The space `L(D)` has an integral basis whose coordinates are values at places `Q i`
(`IsLagrangeBasis`), where the `Q i` are the centres of residue discs with coordinates `f - a i`. -/
theorem IsSeparatingOnComponents.exists_isLagrangeBasis :
    ∃ (e : Basis (Fin D.ell) K D.sections) (Q : _) (b : _ → Branch W L) (a : _ → W),
      M.IsLagrangeBasis e Q ∧ ∀ i, M.IsResidueDisc (b i) (f - algebraMap W L (a i)) (Q i) := by
  -- Almost all points of each component lie under such a disc.
  obtain ⟨e, Q, he, centre⟩ := M.exists_isLagrangeBasis D
    (p := fun Q ↦ ∃ (b : _) (a : W), M.IsResidueDisc b (f - algebraMap W L a) Q)
    fun V hV ↦ (eventually_exists_isResidueDisc hV (hf V hV)).mono
      fun P ⟨a, Q, disc⟩ ↦ ⟨Q, disc.sp_eq, _, a, disc⟩
  choose b a disc using centre
  exact ⟨e, Q, b, a, he, disc⟩

section Global

variable (hD : M.HasNoFibreSection (divForm (diff K f) - D))
  (orthogonal : ∀ q, M.IsOrthogonalAt (divForm (diff K f) - D) f x q)
include hD orthogonal

variable {ι : Type*} [Fintype ι]

/-- **Relations between residues pass to the special fibre.** Let `div df - D` have no nonzero
section on the special fibre, and let the family `x` be orthogonal to this divisor at all points.
Take closed points `p i`, functions `t i` without pole along the components, and `c i ∈ W`. For each
`s ∈ L(D)` let the residues of the `c i s (t i) df` above the `p i` add up to zero. Then so do the
residues of the `c i x (t i) df` at the `p i` on the special fibre. -/
theorem HasNoFibreSection.sum_mul_pairingAt_eq_zero {p : ι → Subalgebra W L} {t : ι → L}
    (t_mem : ∀ i, ∀ V ∈ M.components, t i ∈ V.ring) {c : ι → W} (relation : ∀ s ∈ D.sections,
      ∑ i, c i * ∑ᶠ Q ∈ {Q | M.sp Q = p i}, Q.res (s • t i • diff K f) = 0) :
    ∑ i, residue W (c i) * M.pairingAt f x (p i) (t i) = 0 := by
  -- By Serre duality some `ψ` has the polar parts `c i t i`, which add up to `u q` above `q`.
  classical
  have solvable : ∑ i, (c i : K) • t i • oneOn {Q | M.sp Q = p i} ∈
      (divForm (diff K f) - D).approximable := by
    rw [mem_approximable_sub_iff hf.diff_ne_zero]
    simpa [residueSum_smul_oneOn, Finset.smul_sum, smul_comm _ (c _ : K), smul_smul] using relation
  let u (q) := ∑ i with p i = q, c i • t i
  -- The polar parts are integral, so `ψ` can be taken integral.
  have u_mem (q V) (hV : V ∈ M.components) : u q ∈ V.ring :=
    sum_mem fun i _ ↦ V.isAlgHomOn_red.subalgebra.smul_mem (t_mem i V hV) _
  obtain ⟨ψ, ψ_mem, near : ∀ q, M.IsLocalSection _ q (ψ - u q)⟩ := hD.exists_isLocalSection_sub
    solvable (by simp [u, Finset.sum_filter, eq_comm, ← algebraMap_smul K (c _)])
    fun q b hb ↦ u_mem q _ hb.1
  -- At each point `q` the difference `ψ - u q` is a section, so it is orthogonal to `x`. This gives
  -- the residues of `ξ ψ = x ψ df`. They add up to zero.
  let ξ (s : L) (V : ConstantReduction W L) := V.red s • x V • diff κ (V.red f)
  have residues (q) := calc M.residueAt q (ξ ψ)
    _ = M.residueAt q (ξ (ψ - u q) + ∑ i with p i = q, residue W (c i) • ξ (t i)) :=
      residueAt_congr fun b hb ↦ by
        simp [ξ, b.1.red.map_sub (ψ_mem _ hb.1) (u_mem _ _ hb.1), u, sub_smul, Finset.sum_smul,
          b.1.red_sum_smul c fun i _ ↦ t_mem i _ hb.1]
    _ = M.pairingAt f x q (ψ - u q) +
        ∑ i with p i = q, residue W (c i) * M.pairingAt f x q (t i) := by simp [ξ]
    _ = ∑ i with p i = q, residue W (c i) * M.pairingAt f x (p i) (t i) := by
      rw [orthogonal q _ (near q), zero_add]
      exact Finset.sum_congr rfl (by simp +contextual)
  simpa only [residues, finsum_sum_filter p] using M.finsum_residueAt (ξ ψ)

/-- **Lagrange interpolation on the special fibre.** Let the divisor `div df - D` have no nonzero
section on the special fibre. Let `x` be a family of functions, one on each component, such that at
each point the residues of `x y df` add up to zero for all local sections `y` of `div df - D`. Let
`e` be an integral basis of `L(D)` whose coordinates are the values at the places `Q i`. These are
the centres of residue discs with coordinates `f - a i`, on which `D` is zero (`IsLagrangeBasis`).
Then on each component `x` is a combination of the reductions of the `e i`. The coefficients are the
residues of `x df / (f - a i)` at the branches `b i` under the discs, that is, the values of `x`
where it is regular. -/
theorem HasNoFibreSection.eq_sum_pairingAt_smul_red {Q : ι → Place K L} {b : ι → Branch W L}
    {a : ι → W} (disc : ∀ i, M.IsResidueDisc (b i) (f - algebraMap W L (a i)) (Q i))
    {e : Basis ι K D.sections} (he : M.IsLagrangeBasis e Q)
    {V : ConstantReduction W L} (hV : V ∈ M.components) :
    x V = ∑ i, M.pairingAt f x (M.point (b i)) (f - algebraMap W L (a i))⁻¹ • V.red (e i) := by
  -- Otherwise the values differ at a general point `P`, under a further disc with the centre `Q₀`.
  by_contra ne
  obtain ⟨P, differ, ⟨a₀, Q₀, disc₀⟩, off, regular₀⟩ :=
    ((eventually_value_ne_zero κ (sub_ne_zero.2 ne)).and <|
      (eventually_exists_isResidueDisc hV (hf V hV)).and <|
      (eventually_forall_sp_eq hV D.support.eventually_cofinite_notMem).and <|
      eventually_valuation_le_one κ (x V)).exists
  replace off : ∀ R, M.sp R = M.sp Q₀ → D R = 0 := by simpa [disc₀.sp_eq] using off
  let b₀ : Branch W L := ⟨V, P⟩
  -- The values `c i` of the `e i` at `Q₀` lie in `W` and reduce to their values at `P`.
  have mem (i) : (e i).1 ∈ M.point b₀ :=
    disc₀.sp_eq.le (mem_sp_of_mem_sections (he.mem_sections i) off)
  let c (i) := evalAt disc₀.sp_eq ⟨e i, mem i⟩
  have residue_eq (i) : residue W (c i) = P.value (V.red (e i)) := residue_evalAt ..
  -- On `L(D)` the value at `Q₀` is `∑ c i s(Q i)`.
  have relation (s) (hs : s ∈ D.sections) : Q₀.value s = ∑ i, c i * (Q i).value s := by
    simpa [c, coe_evalAt, mul_comm] using congr(Q₀.value $(he.eq_sum ⟨s, hs⟩))
  -- Index the discs by `Option ι`, with the coefficient `-1` for the further one. By Cauchy's
  -- formula the relation is one between residues, so it passes to the special fibre.
  let c' (i : Option ι) := i.elim (-1) c
  let p (i : Option ι) := M.point (i.elim b₀ b)
  let t (i : Option ι) := (f - algebraMap W L (i.elim a₀ a))⁻¹
  have t_mem (i U) (hU : U ∈ M.components) : t i ∈ U.ring :=
    have gauss : U.IsGauss f := (hf U hU).transcendental
    (gauss.sub_algebraMap _).isUnitIn.inv_mem
  have zero : ∑ i, residue W (c' i) * M.pairingAt f x (p i) (t i) = 0 :=
    hD.sum_mul_pairingAt_eq_zero hf orthogonal t_mem fun s hs ↦ by
      simp [c', p, t, b₀, disc₀.finsum_res_smul_inv_smul_diff off hs, relation s hs,
        (disc _).finsum_res_smul_inv_smul_diff (he.apply_eq_zero _) hs, -Set.mem_ofPred_eq]
  -- The residue on the further disc is the value of `x` at `P`.
  have reduced : P.value (x V) = ∑ i, residue W (c i) * M.pairingAt f x (p i) (t i) := by
    simpa [c', p, t, b₀, disc₀.pairingAt_inv regular₀, neg_add_eq_zero] using zero
  simp [reduced, p, t, residue_eq, mul_comm] at differ

/-- **Duality.** Let the divisor `div df - D` have no nonzero section on the special fibre. A family
`x` of functions on the components that is orthogonal to this divisor at all points is the reduction
of a member of `L(D)` without pole along the components. -/
theorem HasNoFibreSection.exists_red_eq_of_isOrthogonalAt :
    ∃ s ∈ M.sections D, ∀ V ∈ M.components, V.red s = x V := by
  -- Write `x` as its Lagrange interpolation, and lift the coefficients.
  obtain ⟨e, Q, b, a, he, disc⟩ := hf.exists_isLagrangeBasis D
  exact (exists_red_eq_sum he.mem_sections _).imp fun s ↦ .imp_right fun red_eq V hV ↦
    (red_eq V hV).trans (hD.eq_sum_pairingAt_smul_red hf orthogonal disc he hV).symm

end Global

/-! ### Local duality -/

omit hf

variable (M) in
/-- Every divisor on the generic fibre is bounded by a Cartier divisor on the model. -/
theorem exists_le_generic (D : Divisor K L) : ∃ C : M.CartierDivisor, D ≤ C.generic := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, le_rfl⟩
  | add D E hD hE => exact hD.elim fun C hC ↦ hE.elim fun C' hC' ↦ ⟨C + C', add_le_add hC hC'⟩
  | single Q n =>
    -- Some finite map `1 / g` to the line has a pole at `Q`. Take a multiple of its poles.
    obtain ⟨g, cut, zero⟩ := M.exists_isNormalizationAlong_valuation_lt_one Q
    have pole : 1 ≤ poles K g⁻¹ Q := by
      simp only [poles_apply, Q.1.ord_inv, neg_neg]
      exact le_max_of_le_left ((Q.valuation_lt_one_iff cut.transcendental.ne_zero).1 zero)
    refine ⟨|n| • .poles cut.inv, Divisor.single_le ?_ ?_⟩
    · simpa using! smul_nonneg (abs_nonneg n) (poles_nonneg g⁻¹)
    · simpa using! (le_abs_self n).trans (le_mul_of_one_le_right (abs_nonneg n) pole)

variable (M D b) in
/-- Every divisor can be lowered, away from a given closed point, until it has no nonzero section on
the special fibre. -/
theorem exists_le_hasNoFibreSection :
    ∃ N ≤ D, M.HasNoFibreSection N ∧ ∀ Q, M.sp Q = M.point b → N Q = D Q := by
  -- Subtract a large multiple of the poles of a finite map `g` to the line that is regular at the
  -- point. If a Cartier divisor `C` bounds `D`, then one of negative degrees bounds the difference.
  obtain ⟨C, bound⟩ := M.exists_le_generic D
  obtain ⟨g, regular, cut⟩ := M.exists_mem_isNormalizationAlong b.ring
  obtain ⟨n, large⟩ := (((-1 : ℤ) • C).eventually_lt_deg_special cut.deg_special_poles_pos 0).exists
  have none : M.HasNoFibreSection (C + (-n : ℤ) • CartierDivisor.poles cut).generic :=
    CartierDivisor.hasNoFibreSection_of_deg_neg _ (by simpa using large)
  refine ⟨D - n • poles K g, sub_le_self _ (nsmul_nonneg (poles_nonneg g) n),
    fun y hy ↦ none y fun q ↦ (hy q).mono fun Q _ ↦ ?_, fun Q hQ ↦ ?_⟩
  · simpa [CartierDivisor.poles] using bound Q
  · simp [poles_apply, ord_nonneg_of_mem_sp (hQ.ge regular)]

variable (M f x) in
/-- Let `x` be a family of functions, one on each component. For some divisor `G` the residues of
`x y df` at each point add up to zero for all local sections `y` of `G`: these vanish where `x df`
has a pole. -/
theorem exists_forall_isOrthogonalAt : ∃ G, ∀ q, M.IsOrthogonalAt G f x q := by
  -- Each family `z` lifts to a function `s z`. Let `G` bound the poles of the lifts of `x` and
  -- `x f²`. A section `y` of `-G` makes `y x` and `y x f²` regular.
  choose s mem red_eq using M.exists_forall_red_eq
  let x' := x * (·.red f ^ 2)
  let G := poles K (s x) ⊔ poles K (s x')
  refine ⟨-G, fun q y hy ↦ residueAt_apply.trans (finsum_mem_eq_zero_of_forall_eq_zero ?_)⟩
  rintro c ⟨hc, rfl⟩
  have regular (z) (le : poles K (s z) ≤ G) : c.2.1 (c.1.red y * z c.1) ≤ 1 := by
    have hz : s z ∈ M.sections G :=
      mem_sections.2 ⟨Divisor.sections_mono le (mem_sections_poles _), mem z⟩
    have product : y * s z ∈ M.point c :=
      (hy.mul (isLocalSection_of_mem_sections hz _)).mem_point (by simp)
    rw [← red_eq z _ hc, ← c.1.red.map_mul (hy.integral c ⟨hc, rfl⟩) (mem z _ hc)]
    exact redValuation_le_one_of_mem_point product
  -- So `y x df` is regular. At a pole of `f` write `df = -f² d(1 / f)`.
  rw [smul_smul]
  obtain finite | pole := c.2.ring.mem_or_inv_mem (c.1.red f)
  · exact Place.res_smul_diff_eq_zero_of_le_one (regular x le_sup_left) finite
  · rw [← inv_inv (c.1.red f), diff, Derivation.leibniz_inv, smul_smul]
    exact Place.res_smul_diff_eq_zero_of_le_one
      (by simpa [x', mul_assoc] using regular x' le_sup_right) pole

include hf in
/-- **Local duality.** Let `x` be a family of functions, one on each component. Suppose that the
residues of `x y df` at the branches through a point `p` add up to zero for all local sections `y`
of `div df - D` at `p`. Then `x` is the reduction of a local section of `D` at `p`. -/
theorem isReductionOfSectionAt_of_isOrthogonalAt
    (orthogonal : M.IsOrthogonalAt (divForm (diff K f) - D) f x (M.point b)) :
    M.IsReductionOfSectionAt D (M.point b) x := by
  -- Let `x` be orthogonal to `G` everywhere, and let `E` be `div df - D` above `p` and `G`
  -- elsewhere. Lower it away from `p` to a divisor `N` without sections on the special fibre.
  classical
  obtain ⟨G, hG⟩ := M.exists_forall_isOrthogonalAt f x
  set p := M.point b
  let E := (divForm (diff K f) - D).filter (M.sp · = p) + G.filter (M.sp · ≠ p)
  obtain ⟨N, le, hN, above : ∀ Q, M.sp Q = p → N Q = E Q⟩ := M.exists_le_hasNoFibreSection E b
  have everywhere (q) : M.IsOrthogonalAt N f x q := fun y hy ↦ by
    obtain rfl | off := eq_or_ne q p
    · exact orthogonal y (hy.mono (by simp +contextual [above, E]))
    · exact hG q y (hy.mono fun Q hQ ↦ by simpa [E, hQ, off] using le Q)
  -- So `x` lifts to `L(div df - N)`, and above `p` this divisor is `D`.
  rw [← sub_sub_cancel (divForm (diff K f)) N] at hN everywhere
  obtain ⟨s, mem, red_eq⟩ := hN.exists_red_eq_of_isOrthogonalAt hf everywhere
  exact ⟨s, (isLocalSection_of_mem_sections mem p).mono (by simp +contextual [above, E]),
    fun c hc ↦ red_eq _ hc.1⟩

end Curve.Model
