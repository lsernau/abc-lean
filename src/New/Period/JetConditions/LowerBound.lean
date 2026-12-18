import Lib.Automorphic.Degree.Peak
import Lib.Group.Transversal
import New.Period.JetConditions.UpperBound

/-!
# Vanishing along the diagonal imposes many conditions

The determinant method counts the conditions that a set imposes on products of two forms
(`jetConditions`). This file shows that the whole domain imposes many (`diagonalConditionCount`),
also in orders far above the weight; `AuxiliaryForms.AuxiliaryFamily` uses this. Let `X` be a
hermitian symmetric domain in `𝔤_ℝ`, with a lattice of rank `n`, let `Γ(1)` be its group of integral
automorphisms and `Λ` a subgroup of large level. Two points are *within `R`* if their Hodge norms
agree up to the factor `R`, so if their Kobayashi distance, for the disc of curvature `-1`, is at
most `log R`; in the disc, `0` and `r` are within `(1 + r) / (1 - r)`.

Main result (`IsThick.exists_le_diagonalConditionCount`): take `κ = 2 ^ τ t`, where the term `τ t`
of a fast-growing sequence bounds the datum, and let `c`, `c'` be suitable later terms, in use fixed
powers of `log κ`. The level of `Λ` depends on `κ`. Take a weight `k` that is at least `[Γ(1) : Λ]`
and `2 ^ c'`. Vanishing to order `c κ k` along the diagonal of `X × X` puts at least
`[Γ(1) : Λ] (κ k) ^ (2 dim X) / c` conditions on products of two forms of weight `k` for `Λ`. Take a
Lagrange basis `ℓ` of the cusp forms, each nearly largest at its node (`IsLagrangeBasis`). At each
point of an orbit pair `k ^ dim X` of its nodes within a small factor, which keep the points apart,
with `(κ ^ 2 k) ^ dim X` nodes within a small multiple of `κ ^ 2`. A combination `G` of the products
`ℓ a ⊗ ℓ b` is large at the pair with the largest coefficient. Both nodes are within about `κ` of
their midpoint, at radius at most about `1 - 2 / κ` of a disc. If `z ↦ G (z, θ z)`, for the symmetry
`θ` at the midpoint, had order `2 κ L` there, it would be smaller by `2 ^ L` (Schwarz), up to a
loss `κ ^ O(n k)` from the weight. So the radius `κ ^ 2` costs only about `κ` in the order.
-/

open Matrix Set Submodule Topology

namespace HermitianDatum

variable {n k κ r : ℕ} {D : HermitianDatum n} {Λ : Subgroup D.aut} {β : Type}
  [Fintype β] {x : Fin n → ℝ}

/-- **Near pairs of nodes impose independent conditions.** Take a basis `ℓ` of the cusp forms of
weight `k`, with `r` members, that is dual to the values at points `p`, its *nodes*; let each member
have Petersson norm `1` at its node and less than `2` everywhere (`IsLagrangeBasis`). Take distinct
pairs `π q` of nodes whose orbits have points with Hodge norms that agree up to the factor `κ ^ 2`,
where `2 κ ≤ 2 ^ E`. Let `4 r² < 2 ^ L`. Vanishing to an order `j ≥ 2 κ (2 E n k + L)` along the
diagonal puts at least as many independent linear conditions (`diagonalConditionCount`) on the
products `ℓ a ⊗ ℓ b` as there are pairs. Here `n` is the rank of the lattice; at this order
Schwarz's lemma gains the factor `2 ^ L`. -/
theorem IsLagrangeBasis.card_le_diagonalConditionCount {p ℓ} (nodes : D.IsLagrangeBasis Λ k p ℓ)
    {L} (few : r ^ 2 * 4 < 2 ^ L) {π : β → Bool → Fin r} (injective : π.Injective)
    (near : ∀ q, ∃ γ ∈ Λ, ∃ γ' ∈ Λ,
      D.HodgeNormsComparable (κ ^ 2) (γ • p (π q true)) (γ' • p (π q false)))
    {E j} (hκ : 2 * κ ≤ 2 ^ E) (hj : 2 * κ * (E * n * (k + k) + L) ≤ j) :
    Fintype.card β ≤ D.diagonalConditionCount (D.toHolomorphic ∘ ℓ) j := by
  -- Otherwise a combination of the products satisfies the conditions. Let `q` be the pair with the
  -- largest coefficient, and let the symmetry `θ` at `m` exchange its two points.
  classical
  by_contra! lt
  obtain ⟨c, ne, vanishes⟩ := exists_sum_smul_prod_mem_vanishingIdeal π lt
  have := (Function.ne_iff.1 ne).nonempty
  obtain ⟨q, largest : ‖c q‖ = ‖c‖⟩ := (IsGreatest.pi_norm c).1
  obtain ⟨γ, hγ, γ', hγ', near⟩ := near q
  obtain ⟨m, hm, opposite⟩ := exists_midpoint near.mem near.mem_right
  set θ := D.cartanInvolution m
  have aut : D.IsRealAut θ := isRealAut_cartanInvolution hm
  -- Restrict the products to the graph of `θ`: `P` leaves the first factor and translates the
  -- second. As `θ` fixes `m`, the combination `G` has a zero of high order there.
  let P (l) : Module.End ℂ _ := bif l then 1 else aut.slashHom k
  let F (a) := ℓ (π a true) * D.slash k θ (ℓ (π a false))
  let G := ∑ a, c a • F a
  have keeps {j} : ∀ l, ∀ f ∈ D.vanishingIdeal ⟨m, hm⟩ j, P l f ∈ D.vanishingIdeal ⟨m, hm⟩ j
    | true, _, hf => hf
    | false, _, hf => aut.slashHom_mem_vanishingIdeal.2
      (by simpa only [IsMorphism.onDomain, θ, D.cartanInvolution_mulVec_self] using hf)
  obtain ⟨G', mem, values⟩ : ∃ G' ∈ D.vanishingIdeal ⟨m, hm⟩ j, D.restrict G = G' := by
    refine ⟨_, vanishes ⟨m, hm⟩ trivial P keeps, funext fun y ↦ ?_⟩
    simp [G, F, P, restrict, slash, IsRealAut.slashHom_apply,
      toHolomorphic_apply (f := ℓ _) (nodes.mem_boundedForms _).1]
  have holomorphic : D.IsHolomorphic G := restrict_mem_holomorphic.1 (by simp [values])
  have order : VanishesToOrder G m j (𝓝[D.slice ⊤ m] m) := by
    simpa only [slice_top] using vanishesToOrder_of_mem_vanishingIdeal mem values
  -- The products are bounded, and at the first point `z` of the pair all vanish but that of `q`.
  have norm_eq (a) {y} (hy : y ∈ D.domain) : D.peterssonNorm (k + k) (F a) y =
      D.peterssonNorm k (ℓ (π a true)) y * D.peterssonNorm k (ℓ (π a false)) (θ *ᵥ y) := by
    rw [peterssonNorm_mul, peterssonNorm_slash aut hy]
  have bounded (a y) (hy : y ∈ D.domain) : D.peterssonNorm (k + k) (F a) y < 4 := by
    rw [norm_eq a hy, show (4 : ℝ) = 2 * 2 by norm_num]
    exact mul_lt_mul'' (nodes.lt_two _ _ hy) (nodes.lt_two _ _ (aut.mapsTo hy))
      peterssonNorm_nonneg peterssonNorm_nonneg
  set z := γ • p (π q true)
  have node (a) : D.peterssonNorm (k + k) (F a) z = if q = a then 1 else 0 := by
    rw [norm_eq a near.mem, opposite, nodes.peterssonNorm_act _ _ γ hγ,
      nodes.peterssonNorm_act _ _ γ' hγ']
    simp [← injective.eq_iff, funext_iff, ite_and]
  have large : D.IsLargeAt (k + k) G z (Fintype.card β * 4) := isLargeAt_sum ne largest bounded node
  -- So the combination is large at `z`, which is within `κ` of `m`, against Schwarz's lemma.
  have half : D.HodgeNormsComparable κ z m := by simpa using near.half hm opposite
  have pairs : Fintype.card β ≤ r ^ 2 := by simpa using Fintype.card_le_of_injective π injective
  have schwarz : D.peterssonNorm (k + k) G z ≤
      Fintype.card β * 4 * D.peterssonNorm (k + k) G z / 2 ^ L :=
    half.symm.peterssonNorm_le_of_vanishesToOrder (isNormalisedSubalgebra_top hm)
      ((slice_top m).ge near.mem) (holomorphic.mono (sep_subset ..)) hκ
      (fun y hy _ ↦ (large y hy.1).le) hj order
  have gain : Fintype.card β * 4 < 2 ^ L := by grw [pairs, few]
  exact schwarz.not_gt <|
    (div_lt_iff₀' (by positivity)).2 (mul_lt_mul_of_pos_right (mod_cast gain) large.pos)

/-- **Many independent jets along the diagonal.** Let the term `τ t` of a fast-growing sequence
(`GrowthScale`) bound the discriminant, with `3 ^ n ≤ τ.dim t` for the rank `n` (`DiscrLE`), and
the inverse squared Hodge norms of nonzero lattice vectors at some point `x` (`IsThick`). Put
`κ = 2 ^ τ t` and `c = τ (t + 50)`, in use a fixed power of
`τ t`. Let the level of `Λ` be a multiple of `τ (t + 30) * 2 ^ τ (t + 35)`, and let the weight `k`
be at least the index and `2 ^ τ (t + 85)`. There are forms `F a` of weight `k` for `Λ` such that
vanishing to order `c κ k` along the diagonal of `X × X` puts at least
`[Γ(1) : Λ] (κ k) ^ (2 dim X) / c` linear conditions on the combinations of the `F a ⊗ F b`. Here
`Γ(1)` is the group of integral automorphisms, and `k ^ dim X` counts the nodes near one point. The
shifts `30`, `35`, `50`, `85` count, in use, only fixed powers of `τ t`; then the bounds for the
level and for `k` are quasi-polynomial in `κ`. -/
theorem IsThick.exists_le_diagonalConditionCount {τ : GrowthScale} {t : ℕ}
    (thick : D.IsThick (τ t) x) (disc : D.DiscrLE τ t)
    (deep : Λ ≤ D.congruenceSubgroup (τ (t + 30) * 2 ^ τ (t + 35))) [Λ.FiniteIndex]
    (hΛ : Λ.index ≤ k) (hk : 2 ^ τ (t + 85) ≤ k) :
    ∃ (r : ℕ) (F : Fin r → D.holomorphic), (∀ a, F a ∈ D.formSpace Λ k) ∧
      Λ.index * ((2 ^ τ t * k) ^ D.dim) ^ 2 ≤
        τ (t + 50) * D.diagonalConditionCount F (τ (t + 50) * 2 ^ τ t * k) := by
  -- Take a Lagrange basis, and the translates of `x` by a transversal `T` of `Λ` in a congruence
  -- group `Γ` of small index.
  set κ := 2 ^ τ t with hκ
  set d := τ.dim t with hd
  have dim_le : n ≤ d := disc.dim_le
  obtain ⟨r, p, ℓ, nodes⟩ := exists_isLagrangeBasis Λ k
  have few : r ≤ 8 ^ k := nodes.card_le_pow disc hΛ (Nat.lt_two_pow_self.le.trans hk)
  refine ⟨r, D.toHolomorphic ∘ ℓ, fun a ↦ toHolomorphic_mem_formSpace
    (nodes.mem_automorphicForms a), ?_⟩
  let Γ := D.congruenceSubgroup (τ (t + 30))
  have le : Λ ≤ Γ := deep.trans (congruenceSubgroup_anti (dvd_mul_right ..))
  have index : Γ.index ≤ τ (t + 50) :=
    index_congruenceSubgroup_le (disc.mono le_self_add).dim_le ⟨τ.one_le _, by small⟩
  obtain ⟨T, hT, -, card_eq : T.card = Λ.relIndex Γ⟩ := Λ.exists_transversal Γ
  -- For `R ≤ κ ^ 2` there are `(R k) ^ dim X` nodes within a multiple of `d R` of each translate.
  -- To allow so large an `R`, read the hypotheses on the scale `υ s = 2 ^ τ s`; the shifts `35` and
  -- `85` are those of `exists_nodes_near`.
  let υ := τ.expSameDim
  have disc' : D.DiscrLE υ t := ⟨disc.pow_le, disc.natAbs_det_le.trans Nat.lt_two_pow_self.le⟩
  have deep' : Λ ≤ D.congruenceSubgroup (υ (t + 35)) :=
    deep.trans (congruenceSubgroup_anti (dvd_mul_left ..))
  have many (R : ℕ) (hR : R ∈ Icc 1 (υ (t + 1))) (g : T) :
      ∃ e : Fin ((R * k) ^ D.dim) ↪ Fin r,
        ∀ a, ∃ γ ∈ Λ, D.HodgeNormsComparable (3 * (d * R) * 96 ^ 2) (g.1.1 • x) (γ • p (e a)) :=
    have thick' : D.IsThick (υ t) (g.1.1 • x) :=
      (thick.act_of_mem_aut _).mono (mod_cast Nat.lt_two_pow_self.le)
    nodes.exists_nodes_near thick' disc' deep' hΛ hk hR (hL := le_rfl)
  choose e γ hγ near using many 1 ⟨le_rfl, Nat.one_le_two_pow⟩
  choose e' γ' hγ' near' using many (κ * κ)
    ⟨Nat.pos_of_ne_zero (by positivity), show κ * κ ≤ 2 ^ τ (t + 1) by small⟩
  -- A node for `R = 1` determines its translate. Indeed `g⁻¹ γ` in `Γ` takes the node near `x`, and
  -- an orbit of `Γ` has only one point so near `x`, by the size of the level `τ (t + 30)`.
  have back (g a) : D.HodgeNormsComparable (3 * (d * (1 : ℕ)) * 96 ^ 2) x
      ((g.1.1⁻¹ * γ g a) • p (e g a)) := by
    have := (near g a).mulVec (isRealAut_coe g.1.1⁻¹)
    change D.HodgeNormsComparable _ (g.1.1⁻¹ • g.1.1 • x) (g.1.1⁻¹ • γ g a • p (e g a)) at this
    simpa [smul_smul] using this
  have mem (g a) : g.1.1⁻¹ * γ g a ∈ Γ := mul_mem (inv_mem g.1.2) (le (hγ g a))
  have determines {g g' a a'} (eq : e g a = e g' a') : g = g' := by
    have same : g.1.1⁻¹ * γ g a = g'.1.1⁻¹ * γ g' a' := thick.eq_of_hodgeNormsComparable disc
      (mem g a) (mem g' a') (back g a) (eq ▸ back g' a') (le := by small)
    have coset : g.1.1 * g'.1.1⁻¹ ∈ Λ := by
      simpa [inv_mul_eq_iff_eq_mul.1 same, mul_assoc] using mul_mem (hγ g a) (inv_mem (hγ g' a'))
    exact Subtype.ext (hT.eq_of_mul_inv_mem g.2 g'.2 coset)
  -- Pair the nodes for `R = 1` with those for `R = κ ^ 2` at the same translate.
  let π : T × _ × _ → Bool → Fin r := fun (g, a, b) l ↦ bif l then e g a else e' g b
  have injective : π.Injective := fun (g, a, b) (g', a', b') eq ↦ by
    obtain rfl : g = g' := determines (congrFun eq true)
    rw [(e g).injective (congrFun eq true), (e' g).injective (congrFun eq false)]
  -- The nodes of a pair are within `κ' ^ 2`, where `κ'` is a small multiple of `κ`.
  set κ' := 3 * 96 ^ 2 * d * κ with hκ'
  have close (g a b) : D.HodgeNormsComparable (κ' ^ 2) (γ g a • p (e g a)) (γ' g b • p (e' g b)) :=
    ((near g a).symm.trans (near' g b)).mono <| by
      simp only [κ']
      push_cast
      exact le_of_eq (by ring)
  -- As `k ≠ 0`, a gain of `8 ^ (3 k)` in Schwarz's lemma exceeds `4 r²`.
  have gain := calc r ^ 2 * 4
    _ ≤ (8 ^ k) ^ 2 * 4 := by grw [few]
    _ < (8 ^ k) ^ 2 * 8 ^ k := by
      gcongr
      linarith [Nat.le_self_pow ((Nat.two_pow_pos _).trans_le hk).ne' 8]
    _ = 2 ^ (3 * (3 * k)) := by
      rw [pow_mul]
      ring
  -- So with `E = τ (t + 20)` and `L = 9 k` an order `c κ k` suffices, and the pairs are as many
  -- independent conditions.
  have order := calc 2 * κ' * (τ (t + 20) * n * (k + k) + 3 * (3 * k))
    _ = 6 * 96 ^ 2 * d * (2 * τ (t + 20) * n + 9) * κ * k := by ring
    _ ≤ τ (t + 50) * κ * k := by
      gcongr
      small
  have count : T.card * (k ^ D.dim * (κ * κ * k) ^ D.dim) ≤
      D.diagonalConditionCount (D.toHolomorphic ∘ ℓ) (τ (t + 50) * κ * k) := by
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, one_mul]
      using nodes.card_le_diagonalConditionCount gain injective
        (near := fun (g, a, b) ↦ ⟨_, hγ g a, _, hγ' g b, close g a b⟩)
        (hκ := show 2 * κ' ≤ 2 ^ τ (t + 20) by small) (hj := order)
  calc Λ.index * ((κ * k) ^ D.dim) ^ 2
    _ = Γ.index * (T.card * (k ^ D.dim * (κ * κ * k) ^ D.dim)) := by
      rw [card_eq, ← Subgroup.relIndex_mul_index le]
      ring
    _ ≤ _ := by grw [index, count]

end HermitianDatum
