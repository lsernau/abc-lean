import Lib.MixedDomain.HeisenbergDatum
import Lib.MixedDomain.Model.QuasiProjective

/-!
# Heisenberg towers and products of theta towers

This file builds projective models of mixed Shimura varieties from given ones. A theta tower on a
mixed datum is an algebraic model of the pure Shimura variety together with a compatible family of
principally polarised abelian varieties; it embeds the mixed Shimura variety in projective space by
products of theta functions and pure coordinates. A theta tower on `M` induces one on each
Heisenberg datum over `M`, whose abelian fibres are powers of those of `M` (`heisenberg`). Two theta
towers have a product (`prod`), whose coordinates are a subfamily of the Segre product of the
coordinates of the factors (`exists_θ_prod_eq`). This holds because the theta functions
of a product of abelian varieties are products of theta functions of the factors
(`unitaryCoord_pair`).
`New.Mixed.ThetaModel.Effective` and `Lib.MixedDomain.Model.Projection` use these towers.
-/

open Matrix HermitianDatum SiegelSpace Set
open scoped Pointwise Kronecker

noncomputable section

namespace PolarizedMixedDatum.ThetaTower

variable {n n' : ℕ} {α α' β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] {M : PolarizedMixedDatum n α β}
  {M' : PolarizedMixedDatum n' α' β'} (𝒯 : M.ThetaTower) (𝒯' : M'.ThetaTower)

variable (β') in
/-- The theta tower on the Heisenberg datum over `M` with index set `β'`. It has the same pure tower
as `𝒯`, and its abelian fibres are powers of those of `𝒯`. The Galois action on torsion points and
the arithmetic group act diagonally on the factors of the power. -/
def heisenberg : (M.heisenberg β').ThetaTower where
  pureTower := 𝒯.pureTower
  exists_isMarking marking := (𝒯.exists_isMarking marking).imp'
    (Units.map (symplecticPower (β' ⊕ β')).toMonoidHom) fun g hg =>
    { isMarking := hg.isMarking.power
      level := map_tensorOne_eq_one hg.level
      commute _ := commute_symplecticPower g.1 _ }
  dvd_level := 𝒯.dvd_level
  exists_aut γ hγ :=
    have ⟨a, γ_eq, level⟩ := 𝒯.exists_aut γ hγ
    ⟨a.heisenberg β', γ_eq, map_tensorOne_eq_one level⟩
  hasMonomialNulls := 𝒯.hasMonomialNulls.power _

/-- The product of two theta towers, on the product of their mixed data. Its pure tower and its
abelian fibres are the products of those of the factors, and its level is the greatest common
divisor of their levels. -/
def prod : (M.prod M').ThetaTower where
  pureTower := 𝒯.pureTower.prod 𝒯'.pureTower
  exists_isMarking marking := by
    -- Take the block sum of markings `g` and `g'` of the factors.
    obtain ⟨_, left, _, right, -⟩ := marking
    obtain ⟨⟨g, hg⟩, g', hg'⟩ := 𝒯.exists_isMarking left, 𝒯'.exists_isMarking right
    have blocks := hg.isMarking.prod hg'.isMarking
    refine ⟨blocks.isUnit.unit, blocks, ?_, fun o => ?_⟩
    · exact map_directSum_eq_one hg.level hg'.level
    · simp only [PolarizedMixedDatum.prod, map_directSum, Int.cast_zero]
      exact Commute.map (.prod (hg.commute _) (hg'.commute _)) pairBlocks
  dvd_level := Nat.dvd_gcd 𝒯.dvd_level 𝒯'.dvd_level
  exists_aut := by
    rintro _ ⟨⟨γ, γ'⟩, ⟨mem, mem'⟩, rfl⟩
    obtain ⟨⟨a, rfl, level⟩, a', rfl, level'⟩ := 𝒯.exists_aut γ mem, 𝒯'.exists_aut γ' mem'
    refine ⟨a.pair a', rfl, ?_⟩
    exact map_directSum_eq_one (map_intCast_eq_one_of_dvd (Nat.gcd_dvd_left ..) level)
      (map_intCast_eq_one_of_dvd (Nat.gcd_dvd_right ..) level')
  hasMonomialNulls :=
    .prod (𝒯.hasMonomialNulls.segreProduct_left _ _ 𝒯'.pureTower.isBoundary.nonempty)
      (𝒯'.hasMonomialNulls.segreProduct_right _ _ 𝒯.pureTower.isBoundary.nonempty)

/-- **Theta coordinates of a product.** An index consists of a kind (`none`, or a coordinate of the
toric part) and a characteristic. In the unitary normalisation the coordinate of `(p, q)` with the
characteristic `(a, a')` is a product of coordinates of `p` and of `q`. A coordinate of `W ⊕ W'`
goes to the factor to which it belongs, and the other factor gets the kind `none`. -/
theorem _root_.PolarizedMixedDatum.unitaryCoord_pair (p : M.Point) (q : M'.Point) (o a a') :
    (M.prod M').unitaryCoord (p.pair q) (o, pair a a') =
      M.unitaryCoord p (o.bind Sum.getLeft?, a) * M'.unitaryCoord q (o.bind Sum.getRight?, a') := by
  -- The period matrix and the endomorphisms are block diagonal. So the theta functions multiply,
  -- and the characters add.
  have τ_eq : (M.prod M').τ (p.pair q).y = (M.τ p.y).prod (M'.τ q.y) := by
    simp [Point.pair, PolarizedMixedDatum.prod, Function.comp_def]
  have point_eq : (M.prod M').torusPoint o (p.pair q) =
      pair (M.torusPoint (o.bind Sum.getLeft?) p) (M'.torusPoint (o.bind Sum.getRight?) q) := by
    simp [torusPoint_apply, Point.pair, PolarizedMixedDatum.prod, map_directSum]
  rw [unitaryCoord, τ_eq, point_eq, character_sum, mul_add, Complex.exp_add,
    unitaryThetaVector_pair]
  exact mul_mul_mul_comm ..

/-- **The model of a product is a part of the Segre product of the models.** There is a map `c` from
the coordinates of the product model to pairs of coordinates of the factors such that the image of
`(p, q)` is given by the products `x_i y_j` selected by `c` if and only if the image of `p` is given
by `x` and the image of `q` by `y`. -/
theorem exists_θ_prod_eq : ∃ c, ∀ {p q x y}, p ∈ M.domain → q ∈ M'.domain →
    (Proportional ((𝒯.prod 𝒯').θ (p.pair q)) (segreProduct x y ∘ c) ↔
      Proportional (𝒯.θ p) x ∧ Proportional (𝒯'.θ q) y) := by
  -- Split the kind `o` as in `unitaryCoord_pair`, and the characteristic `a` into its two blocks.
  let c : (𝒯.prod 𝒯').model.κ → 𝒯.model.κ × 𝒯'.model.κ := fun ((o, a), i, i') =>
    (((o.bind Sum.getLeft?, a ∘ Sum.map .inl .inl), i),
      (o.bind Sum.getRight?, a ∘ Sum.map .inr .inr), i')
  refine ⟨c, fun {p q x y} hp hq => ?_⟩
  have θ_eq : Proportional (segreProduct (𝒯.θ p) (𝒯'.θ q) ∘ c) ((𝒯.prod 𝒯').θ (p.pair q)) := by
    -- Both the unitary theta coordinates and the pure coordinates are products.
    let s := ((M.prod M').logFactor (p.pair q) - M.logFactor p - M'.logFactor q).exp
    have pure (i i') : (𝒯.prod 𝒯').pureTower.θ (p.pair q).y (i, i') =
        𝒯.pureTower.θ p.y i * 𝒯'.pureTower.θ q.y i' := congrFun (segreMap_append ..) _
    have entry (o a a' i i') : (𝒯.prod 𝒯').θ (p.pair q) ((o, pair a a'), i, i') =
        s * (𝒯.θ p ((o.bind Sum.getLeft?, a), i) * 𝒯'.θ q ((o.bind Sum.getRight?, a'), i')) := by
      simp [θ, thetaCoord, unitaryCoord_pair, pure, s, Complex.exp_sub, field]
    refine ⟨s, Complex.exp_ne_zero _, funext fun ((o, a), i, i') => ?_⟩
    obtain ⟨a, a', rfl⟩ := exists_eq_pair a
    simpa [c, segreProduct] using entry o a a' i i'
  -- Each of `p` and `q` has a nonzero coordinate of the kind `none`, that is, of the block that
  -- does not depend on the coordinate in `W`. The part `c` holds the column and the row through it.
  obtain ⟨⟨a, i, hi⟩, b, j, hj⟩ := 𝒯.exists_θ_none_ne_zero hp, 𝒯'.exists_θ_none_ne_zero hq
  have column : ∀ l, (l, (none, b), j) ∈ range c := fun ((o, a'), i') =>
    ⟨((o.map .inl, pair a' b), i', j), by cases o <;> simp [c]⟩
  have row : ∀ l, (((none, a), i), l) ∈ range c := fun ((o, b'), j') =>
    ⟨((o.map .inr, pair a b'), i, j'), by cases o <;> simp [c]⟩
  calc _ ↔ Proportional (segreProduct (𝒯.θ p) (𝒯'.θ q) ∘ c) (segreProduct x y ∘ c) :=
        ⟨θ_eq.trans, θ_eq.symm.trans⟩
    _ ↔ _ := proportional_segreProduct_comp_iff hi hj column row

variable {𝒯 𝒯'} in
/-- An automorphism of `ℂ` carries `z` to `w` in the model of the product if and only if it carries
the two projections of `z` to those of `w` in the models of the factors. -/
theorem isConjugate_prod_iff {τ : ℂ ≃+* ℂ} {z w} : (𝒯.prod 𝒯').model.IsConjugate τ z w ↔
    𝒯.model.IsConjugate τ (Hom.fst M M' z) (Hom.fst M M' w) ∧
      𝒯'.model.IsConjugate τ (Hom.snd M M' z) (Hom.snd M M' w) := by
  obtain ⟨⟨p, q, rfl⟩, x, y, rfl⟩ := Point.exists_eq_pair z, Point.exists_eq_pair w
  let θ := (𝒯.prod 𝒯').θ
  -- Both sides ask that the four points lie in the domains. It remains to compare coordinates.
  suffices p ∈ M.domain → q ∈ M'.domain → x ∈ M.domain → y ∈ M'.domain →
      (Proportional (τ ∘ θ (p.pair q)) (θ (x.pair y)) ↔
        Proportional (τ ∘ 𝒯.θ p) (𝒯.θ x) ∧ Proportional (τ ∘ 𝒯'.θ q) (𝒯'.θ y)) by
    simp only [Hom.fst_pair, Hom.snd_pair, QuasiProjectiveModel.isConjugate_iff,
      pair_mem_domain_iff]
    tauto
  intro hp hq hx hy
  -- The automorphism `τ` preserves products, and these determine the images of `x` and of `y`.
  obtain ⟨c, segre⟩ := 𝒯.exists_θ_prod_eq 𝒯'
  let products := segreProduct (τ ∘ 𝒯.θ p) (τ ∘ 𝒯'.θ q) ∘ c
  have image : Proportional (τ ∘ θ (p.pair q)) products := by
    simpa [products, ← comp_segreProduct] using! ((segre hp hq).2 ⟨.rfl, .rfl⟩).map τ
  calc _ ↔ Proportional (θ (x.pair y)) products :=
        ⟨(·.symm.trans image), (image.trans ·.symm)⟩
    _ ↔ _ := (segre hx hy).trans ⟨.imp .symm .symm, .imp .symm .symm⟩

end PolarizedMixedDatum.ThetaTower
