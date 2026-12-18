import New.Mixed.ThetaModel.DiscGrowth
import New.Mixed.Counting.Tameness
import New.Shimura.ZilberPink.Counting.Incidence
import New.Mixed.Descent.Arithmetic
import New.Mixed.Counting.PolynomialArc

/-!
# Counting the conjugates of an optimal point

This is the point count of the Pila–Zannier strategy for Zilber–Pink on a mixed Shimura variety.
`New.Mixed.Heights.NoDescent` and `New.Mixed.Optimal` use it to bound degrees. Let `p` be an optimal
point (`IsOptimalPoint`, explained in `PolynomialArc`) of a variety cut out in bounded degree over a
field `K ⊆ ℂ` over which the projective model `𝒯` is defined, and let `m` be any large number. The
*complexity* of a special subvariety bounds integer generators of its Lie algebra. Main results: `p`
has degree less than `m` over `K` in two cases.
* Its special closure has complexity at most a fixed power of `m`
  (`exists_lt_pointDegreeLE_of_isSpecialOfComplexityLE`).
* A *descent* of such complexity takes `p` to a point over `K` of the fixed second variety
  `𝒯.centralQuotientTower` (`exists_lt_pointDegreeLE_of_descendsTo`). A descent is a special
  correspondence that contracts only directions in the special closure of `p` (`IsDescent`), such as
  `(x, y) ↦ x ^ j / y ^ i` on `𝔾ₘ²`, which takes `(2 ^ i, 2 ^ j)` to `1`.

In the first case take for `m` the degree of `p`, if the complexity is a power of it: then `m` is
not large. In the second, adjoin the image of the descent to `K`, which lowers the degree. In both
cases each conjugate satisfies a linear condition of small complexity that lets it move only inside
its special closure (`CutsOutSubdomain`). Then `p` has degree less than `m`
(`exists_lt_pointDegreeLE_of_cutsOutSubdomain`); in the proof Ax–Schanuel and a count of Pila–Wilkie
type, polynomial in the logarithm of the height, bound the number of conjugates by a power of
`log m`.
-/

open Growth Matrix Module Khovanskii Set Topology
open scoped Pointwise

noncomputable section

/-- A fixed power of `log m` is less than `m` for large `m`. Here the exponent is a term `σ u` of a
growth scale in which each term may serve as an exponent one level later (`Absorbs id`), and `m`
exceeds the tenth term after it. -/
theorem GrowthScale.Absorbs.log_pow_lt {σ : GrowthScale} (hσ : σ.Absorbs id) {u m : ℕ}
    (hm : σ (u + 10) < m) : (Nat.log 2 m + 2) ^ σ u < m := by
  -- Otherwise `m` is at most a power of its logarithm, hence too small.
  contrapose! hm with many
  have le_log_pow : m ≤ (2 * (Nat.log 2 m + 1)) ^ σ u := many.trans (by gcongr; omega)
  exact (Nat.le_of_le_mul_log_pow le_log_pow).trans (by small)

/-- A power of `m` is at most the exponential of the next power of `log m`:
`(m + 2) ^ σ s ≤ 2 ^ (log₂ m + 2) ^ σ (s + 1)`. -/
theorem GrowthScale.pow_le_two_pow_pow_log (σ : GrowthScale) (m s : ℕ) :
    σ.exp (m + 2) s ≤ 2 ^ σ.exp (Nat.log 2 m + 2) (s + 1) := by
  let ρ := σ.exp (Nat.log 2 m + 2)
  refine ρ.pow_le_two_pow ?_ (ρ.dim_le_size s)
  calc m + 2 ≤ 2 ^ (Nat.log 2 m + 2) := by grind [Nat.lt_pow_succ_log_self one_lt_two m]
    _ ≤ 2 ^ ρ s := Nat.pow_le_pow_right two_pos (σ.add_two_le_pow ..)

namespace PolarizedMixedDatum

variable {n n' : ℕ} {α α' β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] {M : PolarizedMixedDatum n α β}
  {M' : PolarizedMixedDatum n' α' β'} {σ : GrowthScale} {s : ℕ} {p : M.Point} {q : M'.Point}
  {Y : Set M.Point}

/-! ### Linear conditions that cut out a subdomain

The Lie algebra of `M` is `ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, and `a.t` is the coefficient of the grading element `w`
in `a`. It vanishes on brackets and is `-1 / 2` on each Hodge cocharacter `μ x`. Let `d x` be the
dimension of the special closure of `x` (`specialDim`). A subspace *cuts out a subdomain* of
dimension at most `d x` at `x` (`CutsOutSubdomain`) if it is a complex subalgebra that contains
`μ x` and lies in `U_ℂ` for a special subdomain `X_U` of dimension at most `d x`. The
complexified Mumford–Tate algebra is the first example. The condition serves in its place: along a
family of points that satisfy it, Ax–Schanuel gives a subvariety `Z ∋ x` of `Y` in a special `S`
with `dim S ≤ d x + dim Z`, and `Z` is a point if `x` is optimal (`coord_mem_of_liesOverSlice`). -/

/-- An element of the Lie algebra of a product is determined by its two projections. -/
theorem Hom.eq_of_fst_eq_of_snd_eq {c c' : (M.prod M').LieAlg ℂ}
    (first : (Hom.fst M M').complex c = (Hom.fst M M').complex c')
    (second : (Hom.snd M M').complex c = (Hom.snd M M').complex c') : c = c' := by
  -- Each coordinate of the product is one of a factor.
  rw [LieAlg.ext_iff] at first second ⊢
  simp_all [fst, snd, blockDiagonal, map_intCast_submatrix_one_mulVec, funext_iff,
    Fin.forall_fin_add]

variable (M q) in
/-- The linear map `a ↦ (a, -2 t(a) μ_q)` from the complex Lie algebra of `M` to that of `M × M'`,
where `t(a)` is the coefficient of the grading element `w`. As Hodge cocharacters have
`t = -1 / 2`, it takes that of `p` to that of `(p, q)`; it turns a correspondence into a linear
condition on `p` alone. -/
def pairHom : M.LieAlg ℂ →ₗ[ℂ] (M.prod M').LieAlg ℂ where
  toFun a :=
    let b := (-2 * a.t) • q.μ
    .mk a.t (Fin.append a.x b.x) (SiegelSpace.pair a.v b.v) (Sum.elim a.s b.s)
  map_add' a b := by
    ext1 <;> simp [funext_iff, Fin.forall_fin_add, SiegelSpace.pair, mul_add, add_mul]
  map_smul' c a := by
    ext1 <;> simp [funext_iff, Fin.forall_fin_add, SiegelSpace.pair, mul_left_comm, mul_assoc]

@[simp] theorem fst_pairHom (a) : (Hom.fst M M').complex (M.pairHom q a) = a := by
  ext <;> simp [Hom.fst, Hom.blockDiagonal, pairHom, map_intCast_submatrix_one_mulVec]

@[simp] theorem snd_pairHom (a) : (Hom.snd M M').complex (M.pairHom q a) = (-2 * a.t) • q.μ := by
  ext <;> simp [Hom.snd, Hom.blockDiagonal, pairHom, map_intCast_submatrix_one_mulVec, field]

/-- **A descent from `p` to `q` gives a linear condition on `p` alone.** Let the special subdomain
`X_R` of the product be a descent from `p` to `q` (`IsDescent`). Pull `R_ℂ` back along the map
`pairHom` that takes the Hodge cocharacter of any `x` to that of `(x, q)`. The result is a
subalgebra that contains the cocharacter of `p` and lies in the algebra of a special subdomain no
larger than the least one through `p`. For the descent `(x, y) ↦ x ^ j / y ^ i` from
`(2 ^ i, 2 ^ j)` to `1` it is the sum of `ℂ w` and the Lie algebra of the subtorus
`x ^ j = y ^ i`. -/
theorem IsDescent.cutsOutSubdomain {R} (descent : IsDescent R p q) :
    M.periodDomain.CutsOutSubdomain p (R.complexSpan.comap (M.pairHom q)) (specialDim p) := by
  have μ_eq : M.pairHom q p.μ = (p.pair q).μ := by
    apply Hom.eq_of_fst_eq_of_snd_eq <;> simp [← Hom.μ_toFun, neg_div]
  -- It respects brackets, because `t` vanishes on brackets and `⁅q.μ, q.μ⁆ = 0`.
  have lie_eq (a b) : M.pairHom q ⁅a, b⁆ = ⁅M.pairHom q a, M.pairHom q b⁆ := by
    apply Hom.eq_of_fst_eq_of_snd_eq <;> simp [-neg_mul]
  have μ_mem : M.pairHom q p.μ ∈ R.complexSpan := mem_of_eq_of_mem μ_eq descent.mem.2
  have closed (a) (ha : M.pairHom q a ∈ R.complexSpan) (b) (hb : M.pairHom q b ∈ R.complexSpan) :
      M.pairHom q ⁅a, b⁆ ∈ R.complexSpan :=
    lie_eq a b ▸ isSubalgebra_complexSpan _ ha _ hb
  -- The subspace lies in the pull-back `U` of `mt q`: its element `a` is the first component of
  -- `pairHom q a`, whose second component is a multiple of `q.μ ∈ mt q`.
  let U := pullback R (mumfordTateAlgebra q)
  have closure : q ∈ specialSubdomain (mumfordTateAlgebra q) :=
    mem_specialSubdomain_mumfordTateAlgebra descent.mem_domain.2
  have le (a) (mem : M.pairHom q a ∈ R.complexSpan) : a ∈ U.complexSpan := by
    have second : (Hom.snd M M').complex (M.pairHom q a) ∈ (mumfordTateAlgebra q).complexSpan :=
      mem_of_eq_of_mem (snd_pairHom a) (Submodule.smul_mem _ _ closure.2)
    simp only [U, pullback, Hom.complexSpan_map, complexSpan_inf, Hom.complexSpan_comap]
    exact ⟨M.pairHom q a, ⟨mem, second⟩, fst_pairHom a⟩
  -- The subdomain of `mt q` has dimension `d q`, so that of its pull-back has at most `d p`.
  have dim_add_le : sliceDim U + specialDim q ≤ specialDim p + specialDim q :=
    descent.sliceDim_pullback_add_le (isNormalizedBy_mumfordTateAlgebra closure.1)
  exact ⟨μ_mem, closed, U, isSubalgebra_complexSpan, le, Nat.le_of_add_le_add_right dim_add_le⟩

/-! ### Optimal points in a theta tower

The three theorems share their hypotheses. In a growth scale `σ` (`GrowthScale`) that absorbs
Ackermann's function `ack 9`, the term `σ r` bounds the constants of the projective model `𝒯` and
the degree of the equations of the variety `Y`. Their coefficients lie in a field `K` that contains
the number `ζ` over which the model is defined (`hζ`). The hypothesis `still` says that `p` is an
optimal point of `Y`. The number `m` is large (`hm`), and `σ.exp (m + 2) r` is `(m + 2) ^ σ r`. The
letter `τ` stands for an automorphism of `ℂ`. The offsets `602` and `6000` are not sharp. The
count itself is `imageCount_le_of_cutsOutSubdomain`, in
`New.Shimura.ZilberPink.Counting.Incidence`. -/

namespace ThetaTower.ConstantsLE

variable {𝒯 : M.ThetaTower} {K : Subfield ℂ} {r m : ℕ} (hσ : σ.Absorbs (ack 9))
  (bounded : 𝒯.ConstantsLE (σ r)) (hζ : 𝒯.pureTower.ζ ∈ K) (hY : 𝒯.model.IsCutOut K (σ r) Y)
  (still : 𝒯.specialStructure.IsOptimalPoint Y p) (hm : σ (r + 6000) ≤ m)
include hσ bounded hζ hY still hm

/-- **Counting conjugates.** Let `p` be an optimal point of a variety `Y` cut out in degree `σ r`
over a field `K` over which the projective model is defined, and let `m ≥ σ (r + 6000)`. Fix a
linear map `h` from the complex Lie algebra of `M` to that of a datum `M'` of size `σ (r + 2)`; in
the two uses below it is the identity or `pairHom`. Let each conjugate `x` of `p` over `K` in the
Siegel set of size `σ r` (`reducedSet`) satisfy a linear condition of complexity polynomial in `m`:
for some rational subspace `U` of the Lie algebra of `M'` spanned by integral vectors with entries
at most `(m + 2) ^ σ (r + 602)`, the preimage `h⁻¹ U_ℂ` cuts out a subdomain no larger than the
least one through `x` (`CutsOutSubdomain`, `specialDim`). Then `p` has degree less than `m` over
`K`. -/
theorem exists_lt_pointDegreeLE_of_cutsOutSubdomain (size : M'.SizeLE (σ (r + 2)))
    {h : M.LieAlg ℂ →ₗ[ℂ] M'.LieAlg ℂ} (cuts : ∀ τ : Gal(ℂ/K), ∀ x ∈ M.reducedSet (σ r),
      𝒯.model.IsConjugate τ p x → ∃ U : Submodule ℚ (M'.LieAlg ℚ),
        U.SpanSizeLE (σ.exp (m + 2) (r + 602)) ∧
        M.periodDomain.CutsOutSubdomain x (U.complexSpan.comap h) (specialDim x)) :
    ∃ d < m, 𝒯.model.PointDegreeLE K d p := by
  -- Count in the scale `ρ t = (log₂ m + 2) ^ σ t`, `ρ.dim t = σ t`, at the level `u` at which the
  -- Siegel set is tame. The counting theorem adds `60` levels, and `ρ (u + 60) < m` as `m` is
  -- large.
  let ρ := σ.exp (Nat.log 2 m + 2)
  let u := r + 4960
  have lt : ρ (u + 60) < m := hσ.id_of_ack.log_pow_lt (hm.trans_lt' (σ.strictMono (by omega)))
  -- The degree of `p` is at most the number of images of its conjugates `C`.
  have defined := 𝒯.isDefinedOver_specialStructure hζ
  let C := {x | ∃ τ : Gal(ℂ/K), 𝒯.model.IsConjugate τ p x}
  suffices few : 𝒯.model.imageCount C ≤ ρ (u + 60) from
    ⟨_, lt, defined.pointDegreeLE_of_imageCount_conjugates_le (hY.isClosed.subset still.mem) few
      fun τ _ conjugate => ⟨τ, conjugate⟩⟩
  -- The data of the counting theorem have level at most `u`.
  have absorbs : ρ.DimAbsorbs (2 ^ ·) := (hσ.dimAbsorbs_pow _).two_pow_of_ack
  have rows : Fintype.card M'.Index ≤ ρ.dim u :=
    (size.card_index_le (σ := ρ)).trans (ρ.dim_mono (by omega))
  have tame : IsTameOn (ρ u) (ρ.dim u) 𝒯.model.coords (M.reducedSet (σ r)) M.domain :=
    (isTameOn_reducedSet (hσ.of_ack_le (by norm_num)) bounded).mono (ρ.dim_le_size u) le_rfl
      subset_rfl subset_rfl
  have cut : 𝒯.model.IsCutOut univ (ρ u) Y :=
    hY.mono (subset_univ _) (ρ.le_size_of_le_dim le_rfl le_self_add)
  refine PeriodDomain.imageCount_le_of_cutsOutSubdomain 𝒯.isModerateEmbedding
    𝒯.hasSpecialSubdomains Point.isPoly_μ absorbs rows tame cut h ?_
  -- It counts images of reduced optimal points of `Y` with a condition of height at most `2 ^ ρ u`.
  -- Every conjugate `x` has a reduced translate, which is again a conjugate with the same image.
  rintro x ⟨τ, conjugate⟩
  have hx : x ∈ M.domain := conjugate.right_mem
  obtain ⟨a, ha, reduced⟩ := bounded.exists_smul_mem_reducedSet hx
  have moved : 𝒯.model.IsConjugate τ p (a • x) := conjugate.trans (isConjugate_smul ha hx)
  -- It is optimal, and `2 ^ ρ u` exceeds our power of `m`.
  have optimal : 𝒯.specialStructure.IsOptimalPoint Y (a • x) :=
    defined.isOptimalPoint_of_isConjugate hY moved still
  obtain ⟨U, small, hU⟩ := cuts τ _ reduced moved
  have size_le : σ.exp (m + 2) (r + 602) ≤ 2 ^ ρ u :=
    ρ.le_two_pow_of_le_two_pow (σ.pow_le_two_pow_pow_log ..) (by omega)
  rw [← 𝒯.dim_hull moved.right_mem] at hU
  exact ⟨a • x, ⟨reduced, optimal, U, small.mono size_le, hU⟩, proportional_θ_smul ha hx⟩

/-- **An optimal point of small complexity has small degree.** For large `m` (`hm`), an optimal
point of a variety over `K` has degree less than `m` over `K` if its special closure is given by a
Lie algebra spanned by integral vectors with entries at most `(m + 2) ^ σ r`. -/
theorem exists_lt_pointDegreeLE_of_isSpecialOfComplexityLE
    (simple : IsSpecialOfComplexityLE 𝒯.Γ (specialClosure 𝒯.Γ p) (σ.exp (m + 2) r)) :
    ∃ d < m, 𝒯.model.PointDegreeLE K d p := by
  set ω := σ.exp (m + 2)
  refine bounded.exists_lt_pointDegreeLE_of_cutsOutSubdomain hσ hζ hY still hm
    (bounded.datum.mono (by small)) (h := .id) fun τ x reduced conjugate => ?_
  -- The conjugate `X_U` through `x` of the special closure of `p` is small and no larger, so it is
  -- the least one through `x`.
  have fix_ζ : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ := τ.commutes ⟨_, hζ⟩
  obtain ⟨U, small, mem : x ∈ specialSubdomain U,
      dim_le : sliceDim U ≤ 𝒯.model.dim (specialClosure 𝒯.Γ p)⟩ :=
    exists_spanSizeLE_of_isConjugate (σ := ω) fix_ζ conjugate bounded.datum simple
      (𝒯.specialStructure.mem_hull conjugate.left_mem) (reducedSet_mono (ω.dim_le_size r) reduced)
  have dim_eq : 𝒯.model.dim (specialClosure 𝒯.Γ p) = specialDim x := by
    rw [dim_specialClosure conjugate.left_mem, specialDim_eq_of_isConjugate fix_ζ conjugate]
  refine ⟨U, small.mono (by small), mem.2, isSubalgebra_complexSpan, ?_⟩
  -- The subalgebra `U_ℂ` lies in itself.
  exact ⟨U, isSubalgebra_complexSpan, le_rfl, dim_le.trans_eq dim_eq⟩

/-- **An optimal point has small degree over the field of its image under a small descent.** For
large `m` (`hm`), let the optimal point `p` of a variety over `K` descend with complexity
`(m + 2) ^ σ r` to a point `q` (`DescendsTo`) that is defined over `K`. Then `p` has degree less
than `m` over `K`, because the conjugates of the descent join all conjugates of `p` to `q`. The
point `q` lies on `𝒯.centralQuotientTower`, the second mixed Shimura variety, which receives the
quotients by subtori. -/
theorem exists_lt_pointDegreeLE_of_descendsTo {q}
    (descent : 𝒯.DescendsTo 𝒯.centralQuotientTower p q (σ.exp (m + 2) r))
    (rational : HasRatiosIn K (𝒯.centralQuotientTower.θ q)) :
    ∃ d < m, 𝒯.model.PointDegreeLE K d p := by
  -- Work at the level `r + 2` of the product of the two towers. Let `y` be a reduced translate of
  -- `q`. The conditions are preimages under `pairHom y`.
  set ω := σ.exp (m + 2)
  let 𝒯' := 𝒯.centralQuotientTower
  have target : 𝒯'.ConstantsLE (σ (r + 1)) := bounded.centralQuotientTarget hσ
  have product : (𝒯.prod 𝒯').ConstantsLE (σ (r + 2)) := (bounded.mono (by small)).prod hσ target
  have hq := descent.mem_domain.2
  obtain ⟨b, hb, reduced' : b • q ∈ reducedSet _ (σ (r + 1))⟩ :=
    target.exists_smul_mem_reducedSet hq
  set y := b • q
  refine bounded.exists_lt_pointDegreeLE_of_cutsOutSubdomain hσ hζ hY still hm product.datum
    (h := M.pairHom y) fun τ x reduced to_x => ?_
  -- The automorphism `τ` takes `p` to `x` and fixes the image of `q`, which is that of `y`. So the
  -- conjugate of the descent joins `x` to `y`.
  have fixed : 𝒯'.model.IsConjugate τ q q :=
    ⟨hq, hq, (rational.proportional_comp (σ := τ) τ.commutes).symm⟩
  have to_y : 𝒯'.model.IsConjugate τ q y := fixed.trans (isConjugate_smul hb hq)
  have fix_ζ : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ := τ.commutes ⟨_, hζ⟩
  have joined : 𝒯.DescendsTo 𝒯' x y (ω (r + 2)) :=
    (descent.of_isConjugate fix_ζ fix_ζ to_x to_y).mono (ω.mono le_self_add)
  -- Both points are reduced, so a small branch `X_R` of it is a descent from `x` to `y`.
  obtain ⟨R, small : R.SpanSizeLE (ω (r + 602)), branch : IsDescent R x y⟩ :=
    product.exists_isDescent_of_mem_reducedSet joined
      (reducedSet_mono (ω.le_size_of_le_dim le_rfl le_self_add) reduced)
      (reducedSet_mono (ω.le_size_of_le_dim le_rfl (by omega)) reduced')
  exact ⟨R, small, branch.cutsOutSubdomain⟩

end ThetaTower.ConstantsLE

end PolarizedMixedDatum
