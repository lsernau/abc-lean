import New.Period.Translates.AuxiliaryForms.HeckeCore
import New.Period.JetConditions.Defs
import New.Period.JetConditions.LowerBound

/-!
# Auxiliary families, and a lower bound for their jets

The determinant method in the period bound compares the numbers of linear conditions that two sets
of points impose on a space of functions. This file lists what the method needs of that space
(`CongruenceTower.IsAuxiliaryFamily`) and proves the lower bound that one field, `index_mul_le`,
asks for. `AuxiliaryForms.Main` builds the family, applying the bound to the datum `E.datum` of a
Weil restriction.

Let forms `z_i` embed the quotient of level `3` of a hermitian symmetric domain `𝒳`. A *monomial*
of degree `j` is a product of `j` translates `z_i ∣ η` by rational automorphisms `η` of one
denominator (`heckeTranslates`). It is a form for a group `Λ` that fixes them (`heckeCore`), of
index `I` in the group `Γ(1)` of integral automorphisms.

Main result (`IsEmbeddingOfSizeLE.exists_monomials_le_diagonalConditionCount`): let the datum be
quasi-split at all primes and faithful (`IsFaithful`: no nonzero rational element acts trivially).
Let the level `t` of a growth scale `τ` (`GrowthScale`) bound the rank and the discriminant
(`DiscrLE`), and `A = τ t` the size of the embedding and the constant of a thick point (`IsThick`).
Then for some `Λ` inside the principal congruence subgroup of a given level `0 < M ≤ 2 ^ A`, some
`j > 0`, some order `m ≥ j 2 ^ A` and some monomials `Ψ_a`, vanishing to order `m` in each variable
along the diagonal of `𝒳 × 𝒳` puts at least `I m ^ (2 dim 𝒳) / Q` conditions on combinations of the
`Ψ_a (x) Ψ_b (x')`, where `Q = τ (t + 300)` stands for a power of `A`. The count holds for forms of
a large weight for `Λ` (`JetConditions.LowerBound`), and multiplication by one function takes these
into the span of the monomials (`HeckeCore`).
-/

open Matrix Pointwise Size

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {t w r : ℕ}

/-- The columns of the interpolation determinant. They imitate the monomials `x ^ a` of bounded
degree in a transcendence proof, which obey a zero estimate and whose derivatives have bounded
height.

The `Ψ_a` are `r` holomorphic functions on the domain `𝒳'` of the Weil restriction `E`, a power of
the domain of `D`; in use they are forms of one weight for the arithmetic group `Λ`. The number `m`
is the typical order of vanishing, `2 ^ Y` bounds the denominators of Hecke maps, and `Q` bounds all
losses. Heights are measured against the coordinates `θ`, of weight `k = T.weight`, of the lowest
model of the congruence tower `T`. In the fields, `j` is an order of vanishing. A set `Ξ ⊆ 𝒳'`
imposes on a combination of the `Ψ_a ⊗ Ψ_b` the *conditions* of order `j`: to vanish to order `j` in
each variable at the points `(ξ, ξ)` of `𝒳' × 𝒳'`, for `ξ ∈ Ξ`. They span
`jetConditions Bool Ψ Ξ j`, where `Bool` numbers the two variables, and `diagonalConditionCount` is
the dimension of this space for `Ξ = 𝒳'`.

The method uses three fields. By `index_mul_le` all points together impose many conditions. By
`jetConditions_le` so does each set from which zeros of forms spread to all points. By
`hasDominatedJets` a minor of the matrix of conditions has bounded height, so that Liouville's
inequality applies to it. -/
structure CongruenceTower.IsAuxiliaryFamily (T : D.CongruenceTower) (E : D.WeilRestriction)
    (Λ : Subgroup E.datum.aut) (m : ℕ) (Ψ : Fin r → E.datum.holomorphic) (Y Q : ℕ) : Prop where
  /-- The group `Λ` is arithmetic. -/
  finiteIndex : Λ.FiniteIndex
  /-- The bound `Q` is at least two, so that higher powers of it exceed sums of lower ones. -/
  two_le : 2 ≤ Q
  /-- The typical order `m` is positive. -/
  pos : 0 < m
  /-- There are at most `2 ^ Q` functions. -/
  card_le : r ≤ 2 ^ Q
  /-- Conditions spread as zeros do. If forms of weight `l` that vanish to order `c (l + 1)` on the
  orbit `Λ Ξ'` vanish on `Ξ` (`ForcesVanishing`), where `c < Q`, then the conditions of
  order `j ≥ m` on `Ξ` are among those of order `j Q ^ 2` on `Ξ'`. -/
  jetConditions_le : ∀ j ≥ m, ∀ c < Q, ∀ ⦃Ξ Ξ'⦄, E.datum.ForcesVanishing c (Zariski.orbit Λ Ξ') Ξ →
    E.datum.jetConditions Bool Ψ Ξ j ≤ E.datum.jetConditions Bool Ψ Ξ' (j * Q ^ 2)
  /-- The lower bound: all points together impose at least `[Γ(1) : Λ] m ^ (2 dim 𝒳') / Q`
  conditions of order `m`, where `Γ(1)` is the group of integral automorphisms. -/
  index_mul_le : Λ.index * (m ^ E.datum.dim) ^ 2 ≤ Q * E.datum.diagonalConditionCount Ψ m
  /-- Derivatives of order `j = m Q ^ 4` of translates have logarithmic height `2 j Q`. Take a Hecke
  map `β` of denominator at most `2 ^ Y` and a point `y` of the domain of `D`, the diagonal of `𝒳'`.
  The conditions of order `j` at `β (y, …, y)` lie in the span of values at `y` of vectors of forms
  on the diagonal, of weight `2 k j Q`, integral over `ℤ[θ]` and at most
  `2 ^ (2 j Q) |θ| ^ (2 j Q)`. Their jets of order `i` at any `x` are conditions of order
  `i + 2 j Q` at `β (x, …, x)` (`HasDominatedJets`). The entries are products of two derivatives
  that, like Rankin–Cohen brackets, take forms to forms. The order `j` is reached from `m` by two
  uses of `jetConditions_le`. -/
  hasDominatedJets : ∀ β ∈ E.datum.autDenLE (2 ^ Y), ∀ y,
    T.HasDominatedJets (fun x ↦ E.datum.jetConditions Bool Ψ {β • E.diagonalPoint x}) y (m * Q ^ 4)
      (2 * (m * Q ^ 4 * Q))

/-!
### The order may exceed the degree

Put `δ = dim 𝒳` and `I = [Γ(1) : Λ]`. One point `(x, x)` imposes at most `m ^ (2 δ)` conditions
of order `m`, so the bound `I m ^ (2 δ) / Q` is a share of what `I` independent points would give.
The height bound of `Jets` needs an order `m` above the rate at which the heights of values grow,
which is `j` times a large constant. This is why one takes products. There are about `I j ^ δ` forms
of degree `j` (for `Γ(M)` on `ℍ`, a constant times index times weight), too few to carry
`I m ^ δ / Q` independent conditions. But there are `(I j ^ δ) ^ 2` products, and this exceeds
`I m ^ (2 δ)` as soon as `I > (m / j) ^ (2 δ)`.
-/

/-- **Monomials have many jets along the diagonal.** Let `D` be quasi-split at all primes (`good`)
and faithful (`IsFaithful`: no nonzero rational element of `𝔤` acts trivially on `𝒳`, so there is no
compact rational factor), and let forms `z_i` of weight `w` embed the quotient of level `3`. Let
`A` bound the data, let the loss `Q` be a fixed power of `A`, put `R = 2 ^ A`, and let `0 < M ≤ R`.
Then the Hecke core `Λ` of some denominator `N` (`heckeCore`) lies in the principal subgroup of
level `M`, and there are a degree `j > 0`, an order `m ≥ j R` and products `Ψ_a` of `j` translates
`z_i ∣ η`, with `η` of denominator `N`, such that `[Γ(1) : Λ] m ^ (2 dim 𝒳) ≤ Q C`. Here `C` is the
number of linear conditions on a combination of the `Ψ_a ⊗ Ψ_b` to vanish to order `m` along the
diagonal of `𝒳 × 𝒳` (`diagonalConditionCount`). The numbers `N`, `m` and the number of the `Ψ_a` are
at most `2` to a fixed power of `A`, so quasi-polynomial in `R`.

In the statement `A = τ t` and `Q = τ (t + 300)` are terms of a growth scale (`GrowthScale`), in
which later terms stand for powers. The term `τ t` bounds the discriminant (`DiscrLE`), the size of
the embedding, and the inverse squared Hodge norms of nonzero lattice vectors at some point
(`IsThick`). The other offsets only order the sizes: the bound for `N` (`250`) is below that for `m`
(`390`), and a power of this bounds the number of forms (`400`). -/
theorem IsEmbeddingOfSizeLE.exists_monomials_le_diagonalConditionCount {ι : Type} [Fintype ι]
    {z : (Fin n → ℝ) → ι → ℂ} {M : ℕ} {x}
    (degree : D.IsEmbeddingOfSizeLE (D.congruenceSubgroup 3) w (τ t) z)
    (good : D.IsQuasiSplitAtAllPrimes) (faithful : D.IsFaithful) (thick : D.IsThick (τ t) x)
    (disc : D.DiscrLE τ t) (hM : M ∈ Set.Ioc 0 (2 ^ τ t)) :
    ∃ N ∈ Set.Ioc 0 (2 ^ τ (t + 250)), D.heckeCore N ≤ D.congruenceSubgroup M ∧
      ∃ m ≤ 2 ^ τ (t + 390), ∃ j > 0, j * 2 ^ τ t ≤ m ∧
      ∃ r' ≤ 2 ^ τ (t + 400), ∃ Ψ : Fin r' → D.holomorphic,
        (∀ i, Ψ i ∈ Set.range (D.heckeTranslates w (D.holomorphicComponent z) N) ^ j) ∧
        (D.heckeCore N).index * (m ^ D.dim) ^ 2 ≤ τ (t + 300) * D.diagonalConditionCount Ψ m := by
  -- The level of `Λ` is a multiple of `M` and of the level `L` that the count of jets asks for, to
  -- keep the points of an orbit apart.
  let L := τ (t + 40) * 2 ^ τ (t + 45)
  have product : M * L ∈ Set.Ioc 0 (2 ^ τ (t + 150)) :=
    ⟨mul_pos hM.1 (mul_pos (τ.one_le _) (by positivity)), by small [hM.2]⟩
  obtain ⟨N, hN, deep : D.heckeCore N ≤ D.congruenceSubgroup (M * L),
      level : (D.heckeCore N).index ≤ 2 ^ τ (t + 260)⟩ :=
    exists_heckeCore_le good faithful (disc.mono le_self_add) product
  refine ⟨N, hN, deep.trans (congruenceSubgroup_anti (dvd_mul_right M L)), ?_⟩
  -- Take forms of a degree `i` that bounds the index of `Λ`, so of weight `k = w i`, and the order
  -- `m = c κ k`. The numbers `c` and `κ` are those of `IsThick.exists_le_diagonalConditionCount`
  -- ten steps later.
  set R := 2 ^ τ t with hR
  set c := τ (t + 60) with hc
  set κ := 2 ^ τ (t + 10) with hκ
  set i := 2 ^ τ (t + 260) with hi
  set k := w * i with hk
  have i_le : i ≤ k := Nat.le_mul_of_pos_left i degree.pos
  -- Some `h` multiplies all forms of degree `i` into the span of the monomials of degree `j`.
  have := D.finiteIndex_heckeCore hN.1
  let j := 2 * ((D.heckeCore N).relIndex (D.congruenceSubgroup 3) + i)
  let Φ := Set.range (D.heckeTranslates w (D.holomorphicComponent z) N) ^ j
  obtain ⟨h, h_ne, multiplies : ∀ F ∈ D.formSpace (D.heckeCore N) k, h * F ∈ Submodule.span ℂ Φ⟩ :=
    degree.exists_mul_mem_span_heckeTranslates faithful hN.1 i
  have le_m : j * R ≤ c * κ * k :=
    calc j * R ≤ 2 * (i + i) * R := by
          unfold j
          grw [Subgroup.relIndex_le_index, level]
      _ = 4 * R * i := by ring
      _ ≤ κ * k := Nat.mul_le_mul (by small) i_le
      _ ≤ c * κ * k := by grw [← show 1 ≤ c from τ.one_le _, one_mul]
  have m_le : c * κ * k ≤ 2 ^ τ (t + 390) := by small [degree.weight_le]
  -- The monomials are forms for `Λ`, of a weight `w j ≤ m`, so few of them, `Ψ`, span all.
  have span_le : Submodule.span ℂ Φ ≤ D.formSpace (D.heckeCore N) (w * j) :=
    Submodule.span_le.2 fun _ ↦ degree.mem_formSpace_heckeCore
  have := Submodule.finiteDimensional_of_le span_le
  obtain ⟨Ψ, hΨ, span_eq, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ Φ
  have weight_le : w * j ≤ 2 ^ τ (t + 390) := by
    grw [show w ≤ R from τ.le_two_pow_of_le degree.weight_le, mul_comm, le_m, m_le]
  have few : Module.finrank ℂ (Submodule.span ℂ Φ) ≤ 2 ^ τ (t + 400) :=
    calc _ ≤ τ (t + 80) * i * (w * j + 1) ^ D.dim := by
          grw [Submodule.finrank_mono span_le, finrank_formSpace_le disc, level]
      _ ≤ 2 ^ τ (t + 400) := by small [weight_le, D.dim_le_rank.trans disc.dim_le]
  refine ⟨_, m_le, j, by positivity, le_m, _, few, Ψ, hΨ, ?_⟩
  -- Some forms `F` of weight `k` have many jets, as `k` is large and `Λ` has level `L`.
  have large : 2 ^ τ (t + 95) ≤ k := i_le.trans' (by small)
  have level_L : D.heckeCore N ≤ D.congruenceSubgroup L :=
    deep.trans (congruenceSubgroup_anti (dvd_mul_left L M))
  obtain ⟨_, F, forms : ∀ a, F a ∈ D.formSpace (D.heckeCore N) k,
      many : (D.heckeCore N).index * ((κ * k) ^ D.dim) ^ 2 ≤
        c * D.diagonalConditionCount F (c * κ * k)⟩ :=
    IsThick.exists_le_diagonalConditionCount (t := t + 10) (thick.mono (by small))
      (disc.mono le_self_add) level_L (level.trans i_le) large
  -- So have the `Ψ`, as the multiples of the `F` by `h` are combinations of them.
  have count : D.diagonalConditionCount F (c * κ * k) ≤ D.diagonalConditionCount Ψ (c * κ * k) :=
    diagonalConditionCount_le_of_mul_mem_span h_ne fun a ↦ span_eq.ge (multiplies _ (forms a))
  -- The factor `c` of the order costs a power of `c`.
  have loss : (c ^ D.dim) ^ 2 * c ≤ τ (t + 300) := by small [D.dim_le_rank.trans disc.dim_le]
  calc (D.heckeCore N).index * ((c * κ * k) ^ D.dim) ^ 2
    _ = (c ^ D.dim) ^ 2 * ((D.heckeCore N).index * ((κ * k) ^ D.dim) ^ 2) := by ring
    _ ≤ (c ^ D.dim) ^ 2 * c * D.diagonalConditionCount Ψ (c * κ * k) := by
      grw [many, count, mul_assoc _ c]
    _ ≤ _ := Nat.mul_le_mul_right _ loss

end HermitianDatum
