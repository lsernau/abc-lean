import Lib.Chevalley.RootSystem.Deligne

/-!
# Coweight embeddings: at most one root over each root, outside abelian type

This file is the root-system step towards `New.Extras.MumfordTate`, which has the plan and the
glossary of the folder. Let `H'` and `H` be split simple Lie algebras over `ℤ` (`ChevalleyLattice`),
and let the matrix `M` embed the coweights of `H'` in those of `H` so that no root of `H` vanishes
on the image and the Weyl group of `H'` preserves the pull-back of the Killing form of `H`, as for a
subalgebra (a *coweight embedding*, `IsCoweightEmbedding`). Two roots of `H` can restrict to one
root `i` of `H'`, as for `𝔰𝔬(2 m) ⊂ 𝔰𝔩(2 m)` and `F₄ ⊂ E₆`. The main result,
`IsCoweightEmbedding.eq_of_restrict_eq_root`, is that they cannot if there are minuscule coweights
`M ρ` with `i(ρ) = 1` and they fail Deligne's condition. `IntegralCocharacter` deduces that a
subalgebra `H'` is then all of `H`.

*Deligne's condition* asks for a nonzero representation on which, for each of these coweights, any
two elements of degree `1`, or of degree `-1`, act with product zero. It holds for the standard
representation of `𝔰𝔩(2 m)`. It fails in `E₆`, where the smallest representation splits under a
minuscule coweight into three levels, `27 = 1 + 16 + 10`.

Let `α ≠ β` restrict to `i`. They are orthogonal, and the type is `E`
(`IsNonabelianType.exists_isTypeE`), with coroots of norm `2 u`. Let `μ = M ρ ≠ 0` be minuscule of
norm `N`, and let `r` roots lie at `60°` from both `α` and `-β`. Three counts contradict each other;
their proofs do not use the classification.
1. The image of `M` contains a set `S` of minuscule coweights with `#S ≤ 2 u / (2 u - N)` such that
   each root is one on some member (`exists_small_forall_root_degree_eq_one`).
2. The `r` roots all have `γ(α^∨ - β^∨) = 2`. Since `α` and `β` agree on the image of `M`,
   no two of them are one on the same member (`IsSimplyLaced.subsingleton_degree_eq_one`). So
   `r ≤ #S`.
3. But `r = 4 u / (2 u - N)` (`IsTypeE.mul_sub_form_self_of_mem_minuscule`). In `E₆` the
   numbers are `#S ≤ 3` and `r = 6`, in `E₇` they are `#S ≤ 4` and `r = 8`.

## Notation

* An index `j : Fin n` stands for a basis vector of `H`. It is a root if its weight `H.wt j` is not
  zero, and its restriction to `H'` is `H.wt j ᵥ* M`.
* `H.degree ν j` is the pairing `j(ν)` of a root with a coweight, the coweight written first; `ν` is
  *minuscule* if all values are `0` or `± 1`.
* `H.form` is the Killing form on coweights, and the *norm* of `ν` is its squared length
  `H.form ν ν`.
* `H.IsTypeE u` says that `H` has type `E₆`, `E₇` or `E₈` and that its coroots have norm `2 u`. A
  nonzero minuscule coweight has the norm `N = 4 u / 3` in `E₆` and `N = 3 u / 2` in `E₇`; in `E₈`
  there is none.
* `2 k` is the norm in `H` of `η = M i^∨`; for a long root `i` the ratio `k / u` is the Dynkin index
  of the embedding. The products of `η` with the image of `M` are multiples of `k`, so the
  reflection in `i` keeps products modulo `k`. If `α` and `β` lie over `i`, both are `2` on `η`, so
  `η - α^∨ - β^∨` has the norm `2 k - 4 u ≥ 0`. This is the hypothesis `long`, `2 u ≤ k`. For a
  short root of `F₄ ⊂ E₆` one has `η = α^∨ + β^∨` and `k = 2 u`; there the image of `M` has no
  nonzero minuscule coweight.
* `S` is the image of a set of conjugates of `ρ`. It has sum zero and products that agree modulo
  `k`, so distinct members have the product at most `N - 2 u`. The picture is a regular simplex:
  three coweights with products `-2 u / 3` in `E₆`, or four with products `-u / 2` in `E₇`, attain
  the bound.
-/

open Matrix Finset

namespace ChevalleyLattice

variable {n n' : ℕ} {H : ChevalleyLattice n} {H' : ChevalleyLattice n'} {u k : ℤ}
  {μ ν : Fin H.rank → ℤ} {S : Finset (Fin H.rank → ℤ)} {α β : Fin n}

/-- Let all coroots have the Killing norm `2 u`, and let `α`, `β` be orthogonal roots with the same
value on a coweight `ν` of smaller norm. Then at most one root `γ` has `γ(α^∨) - γ(β^∨) = 2` and
`γ(ν) = 1`. Here `H.degree ν γ` is the value `γ(ν)`. -/
theorem IsSimplyLaced.subsingleton_degree_eq_one (laced : H.IsSimplyLaced u)
    (short : H.form ν ν < 2 * u) (hα : H.wt α ≠ 0) (hβ : H.wt β ≠ 0)
    (perp : H.degree (H.coroot β) α = 0) (same : H.degree ν α = H.degree ν β) :
    {γ | H.degree (H.coroot α) γ - H.degree (H.coroot β) γ = 2 ∧
      H.degree ν γ = 1}.Subsingleton := by
  -- For two such roots `x = ν - γ^∨ - δ^∨ + α^∨ - β^∨` would have a negative norm.
  rintro γ ⟨two, one⟩ δ ⟨two', one'⟩
  by_contra ne
  let x := ν - H.coroot γ - H.coroot δ - H.coroot β - H.coroot (H.oppositeRoot α)
  have norm : H.form x x = H.form ν ν - 2 * u * (2 - H.degree (H.coroot γ) δ) := by
    rw [laced.degree_coroot_comm α, laced.degree_coroot_comm β] at two two'
    simp only [x, laced.form_sub_coroot (wt_ne_zero_of_degree_eq_one one), H.degree.map_sub,
      laced.form_sub_coroot (wt_ne_zero_of_degree_eq_one one'), laced.form_sub_coroot hβ,
      laced.form_sub_coroot (i := H.oppositeRoot α) (by simpa), Pi.sub_apply, degree_oppositeRoot]
    linear_combination 2 * u * (same - one - one' - two - two' - perp)
  nlinarith [H.form_self_nonneg x, laced.degree_coroot_le_one (Ne.symm ne), laced.pos]

/-- In an irreducible root system, a finite set of coweights has sum zero if the reflections in all
conjugates of one root `α` preserve it. -/
theorem IsSimple.sum_eq_zero_of_reflection_mem (simple : H.IsSimple) (root : H.wt α ≠ 0)
    (stable : ∀ w : H.weylGroup, ∀ ν ∈ S, H.reflection (w • α) ν ∈ S) : ∑ ν ∈ S, ν = 0 := by
  -- Otherwise a conjugate `j` is positive on the sum. The reflection in `j` permutes `S` and fixes
  -- the sum; but it negates the value of `j`.
  by_contra ne
  obtain ⟨w, pos⟩ := exists_degree_apply_pos simple ne root
  rw [degree_apply] at pos
  set j := w⁻¹ • α
  have permutes : S.map (H.reflection j).1.toEmbedding = S :=
    map_eq_of_subset (forall_mem_map.2 (stable w⁻¹))
  have fixed : H.reflection j (∑ ν ∈ S, ν) = ∑ ν ∈ S, ν := by
    conv_rhs => rw [← permutes]
    simp
  have opposite := H.degree_reflection_self j (∑ ν ∈ S, ν)
  rw [fixed] at opposite
  linarith

/-! ### Sets of minuscule coweights with sum zero in type `E` -/

namespace IsTypeE

-- The coroots have norm `2 u`, and `k ≥ 2 u` is the modulus of the congruences (see the head of the
-- file). The members of `S ∋ μ` have the norm of `μ` and sum zero.
variable (typeE : H.IsTypeE u) (hμ : μ ∈ H.minuscule) (long : 2 * u ≤ k) (mem : μ ∈ S)
  (sum_eq : ∑ x ∈ S, x = 0) (norm : ∀ x ∈ S, H.form x x = H.form μ μ)

include typeE hμ in
/-- In type `E` a coweight with the Killing norm of a minuscule one is minuscule. -/
theorem mem_minuscule_of_form_eq (norm : H.form ν ν = H.form μ μ) : ν ∈ H.minuscule :=
  typeE.mem_minuscule_of_form_self_lt (norm.trans_lt (typeE.form_self_lt hμ))

include long mem sum_eq norm

/-- A bound for a set of coweights with obtuse angles. Let the members of `S ∋ μ` have the same norm
`N = ⟨μ, μ⟩` and sum zero, and let their products with `μ` be congruent to `N` modulo `k ≥ 2 u`.
Then `#S (2 u - N) ≤ 2 u`, because the products with the other members are at most `N - 2 u` and all
add up to zero. Type `E` is not assumed. There `2 u > N`, and the bound reads `#S ≤ 3` for
`N = 4 u / 3` and `#S ≤ 4` for `N = 3 u / 2`. -/
theorem card_mul_sub_form_le (congruent : ∀ x ∈ S, k ∣ H.form μ x - H.form μ μ) :
    #S * (2 * u - H.form μ μ) ≤ 2 * u := by
  -- The products add up to zero, and all but one are at most `N - 2 u`.
  have far (x) (hx : x ∈ S.erase μ) : H.form μ x + (2 * u - H.form μ μ) ≤ 0 := by
    obtain ⟨other, hx⟩ := mem_erase.1 hx
    have lt : 0 < -(H.form μ x - H.form μ μ) := by
      linarith [form_self_pos (H := H) (sub_ne_zero.2 other.symm), H.form_sub_self μ x, norm x hx]
    linarith [Int.le_of_dvd lt (congruent x hx).neg_right]
  calc _ = ∑ x ∈ S, (H.form μ x + (2 * u - H.form μ μ)) := by
        rw [sum_add_distrib, ← map_sum, sum_eq, map_zero, zero_add, sum_const, nsmul_eq_mul]
    _ ≤ _ := by grw [← add_sum_erase _ _ mem, sum_nonpos far, add_zero, add_sub_cancel]

include typeE hμ in
/-- A criterion for a coweight to lie in `S` up to sign. In type `E`, with coroots of Killing norm
`2 u`, let `μ ≠ 0` be minuscule, and let the members of `S ∋ μ` have the norm of `μ` and sum zero.
If `ν` has this norm too and its products with the members of `S` are congruent to each other
modulo some `k ≥ 2 u`, then `ν` or `-ν` lies in `S`. The congruence makes unequal products
differ by `2 u` or more. -/
theorem mem_or_neg_mem (ne : μ ≠ 0) (hν : H.form ν ν = H.form μ μ)
    (congruent : ∀ x ∈ S, k ∣ H.form ν x - H.form ν μ) : ν ∈ S ∨ -ν ∈ S := by
  -- The products have sum zero and `⟨ν, μ⟩ ≠ 0`. So two differ, by `k` or more, and one of them is
  -- at least `u` in size. Minuscule coweights with such a product agree up to sign.
  have minuscule := typeE.mem_minuscule_of_form_eq hμ hν
  have oblique : H.form ν μ ≠ 0 := typeE.form_ne_zero minuscule hμ
    (fun zero ↦ (form_self_pos ne).ne (by simpa [zero] using hν)) ne
  obtain ⟨y, hy, differ⟩ : ∃ y ∈ S, H.form ν y ≠ H.form ν μ := by
    by_contra! same
    simpa [sum_congr rfl same, ne_empty_of_mem mem, oblique] using congr(H.form ν $sum_eq)
  have far : k ≤ |H.form ν y - H.form ν μ| :=
    Int.le_abs_of_dvd (sub_ne_zero.2 differ) (congruent y hy)
  obtain ⟨x, hx, large⟩ : ∃ x ∈ S, u ≤ |H.form ν x| := by
    by_contra! small
    linarith [far.trans (abs_sub ..), small y hy, small μ mem]
  obtain rfl | rfl : ν = x ∨ ν = -x := typeE.eq_or_eq_neg_of_le_abs_form minuscule
    (typeE.mem_minuscule_of_form_eq hμ (norm x hx)) large
  all_goals simp [hx]

end IsTypeE

/-! ### Coweight embeddings -/

/-- A *coweight embedding*: `M` is an injective map from the coweight lattice of a simple `H'` to
that of `H`, the Weyl group of `H'` preserves the Killing form of `H`, and no root of `H` vanishes
on the image. The model is a simple subalgebra whose coweights are integral on `H` and whose Cartan
subalgebra contains regular elements of `H`, such as `𝔰𝔬(2 m)` in `𝔰𝔩(2 m)` or `F₄` in `E₆`. -/
structure IsCoweightEmbedding (H' : ChevalleyLattice n') (H : ChevalleyLattice n)
    (M : Matrix (Fin H.rank) (Fin H'.rank) ℤ) : Prop where
  /-- The root system of `H'` is irreducible. -/
  isSimple : H'.IsSimple
  /-- `M` embeds the coweights of `H'` in those of `H`. -/
  injective : Function.Injective M.mulVec
  /-- The Weyl group of `H'` preserves the pull-back of the Killing form of `H`. -/
  form_map_map : ∀ (w : H'.weylGroup) ν ρ,
    H.form (M *ᵥ w ν) (M *ᵥ w ρ) = H.form (M *ᵥ ν) (M *ᵥ ρ)
  /-- No root of `H` restricts to zero. -/
  vecMul_ne_zero : ∀ {j}, H.wt j ≠ 0 → H.wt j ᵥ* M ≠ 0

namespace IsCoweightEmbedding

variable {M : Matrix (Fin H.rank) (Fin H'.rank) ℤ} (hM : H'.IsCoweightEmbedding H M) {i : Fin n'}
  {μ : Fin H'.rank → ℤ} (root : H'.wt i ≠ 0)
include hM root

omit root in
/-- A coroot of `H'` is dual to its root for the form of `H`:
`2 ⟨M α^∨, M ρ⟩ = ⟨M α^∨, M α^∨⟩ α(ρ)`. -/
theorem two_mul_form_coroot (i) (ρ : Fin H'.rank → ℤ) :
    2 * H.form (M *ᵥ H'.coroot i) (M *ᵥ ρ) =
      H.form (M *ᵥ H'.coroot i) (M *ᵥ H'.coroot i) * H'.degree ρ i :=
  two_mul_coroot_of_invariant (B := H.form.compl₁₂ M.mulVecLin M.mulVecLin) hM.form_map_map i ρ

/-- A small set of minuscule coweights such that every root is one on some member. Let `M` embed the
coweights of `H'` in those of `H` (`IsCoweightEmbedding`), and let `H` have type `E`, with coroots
of Killing norm `2 u`. Let a coroot of `H'` have norm `2 k ≥ 4 u` in `H`, and let `M μ ≠ 0` be
minuscule of norm `N`. There is a set `S` of minuscule coweights in the image of `M` with
`#S (2 u - N) ≤ 2 u`, such that each root `j` of `H` has `j(x) = 1` for some `x ∈ S`. The bound is
that of `IsTypeE.card_mul_sub_form_le`. -/
theorem exists_small_forall_root_degree_eq_one (typeE : H.IsTypeE u)
    (hμ : M *ᵥ μ ∈ H.minuscule) (ne : M *ᵥ μ ≠ 0)
    (norm : H.form (M *ᵥ H'.coroot i) (M *ᵥ H'.coroot i) = 2 * k) (long : 2 * u ≤ k) :
    ∃ S : Finset (Fin H.rank → ℤ), ↑S ⊆ H.minuscule ∩ .range M.mulVec ∧
      #S * (2 * u - H.form (M *ᵥ μ) (M *ᵥ μ)) ≤ 2 * u ∧
        ∀ j, H.wt j ≠ 0 → ∃ x ∈ S, H.degree x j = 1 := by
  -- Let `S` be the image of the conjugates of `μ` whose products are those of `μ` modulo `k`.
  obtain ⟨S', mem'⟩ : ∃ S' : Finset (Fin H'.rank → ℤ), ∀ ν, ν ∈ S' ↔ (∃ w : H'.weylGroup, w μ = ν) ∧
      ∀ ρ, k ∣ H.form (M *ᵥ ρ) (M *ᵥ ν) - H.form (M *ᵥ ρ) (M *ᵥ μ) :=
    ((Set.finite_range fun w : H'.weylGroup ↦ w μ).sep _).exists_finset
  let S := S'.image M.mulVec
  have mem : M *ᵥ μ ∈ S := mem_image_of_mem _ ((mem' μ).2 ⟨⟨1, rfl⟩, by simp⟩)
  -- Products with the conjugates of `i^∨` are multiples of `k`. So the reflections in the
  -- conjugates of `i` preserve `S'`, and the sum is zero.
  have dvd (w : H'.weylGroup) (ρ) : k ∣ H.form (M *ᵥ ρ) (M *ᵥ H'.coroot (w • i)) := by
    obtain ⟨ρ, rfl⟩ := w.1.surjective ρ
    rw [coroot_smul, hM.form_map_map, form_comm]
    exact ⟨H'.degree ρ i, by simpa [norm, mul_assoc] using hM.two_mul_form_coroot i ρ⟩
  have stable (w : H'.weylGroup) (ν) (hν : ν ∈ S') : H'.reflection (w • i) ν ∈ S' := by
    obtain ⟨⟨v, rfl⟩, congruent⟩ := (mem' ν).1 hν
    refine (mem' _).2 ⟨⟨H'.reflection _ * v, rfl⟩, fun ρ ↦ ?_⟩
    simpa [reflection_apply, mulVec_sub, mulVec_smul, sub_right_comm, -zsmul_eq_mul] using
      (congruent ρ).sub ((dvd w ρ).mul_left (H'.degree (v μ) (w • i)))
  have sum_eq : ∑ x ∈ S, x = 0 := by
    rw [sum_image hM.injective.injOn, ← mulVec_sum,
      hM.isSimple.sum_eq_zero_of_reflection_mem root stable, mulVec_zero]
  have norms : ∀ x ∈ S, H.form x x = H.form (M *ᵥ μ) (M *ᵥ μ) := forall_mem_image.2 fun ν hν ↦ by
    obtain ⟨⟨w, rfl⟩, -⟩ := (mem' ν).1 hν
    exact hM.form_map_map w μ μ
  have congruent (ρ) : ∀ x ∈ S, k ∣ H.form (M *ᵥ ρ) x - H.form (M *ᵥ ρ) (M *ᵥ μ) :=
    forall_mem_image.2 fun ν hν ↦ ((mem' ν).1 hν).2 ρ
  have minuscule (x) (hx : x ∈ S) : x ∈ H.minuscule :=
    typeE.mem_minuscule_of_form_eq hμ (norms x hx)
  refine ⟨S, fun x hx ↦ ⟨minuscule x hx, (mem_image.1 hx).imp fun _ ↦ And.right⟩,
    IsTypeE.card_mul_sub_form_le long mem sum_eq norms (congruent μ), fun j hj ↦ ?_⟩
  -- So a root that is one on no member vanishes on `S`.
  by_contra! none
  have nonpos (x) (hx : x ∈ S) : H.degree x j ≤ 0 :=
    Int.le_of_lt_add_one ((le_of_abs_le (minuscule x hx j)).lt_of_ne (none x hx))
  have total : ∑ x ∈ S, H.degree x j = 0 := by
    simpa [degree, dotProduct_sum] using congr(H.degree $sum_eq j)
  have zero : ∀ x ∈ S, H.degree x j = 0 := (sum_eq_zero_iff_of_nonpos nonpos).1 total
  -- But up to sign `S` contains all conjugates of `μ`, and these span.
  have conjugate (w : H'.weylGroup) : H.wt j ᵥ* M ⬝ᵥ w μ = 0 := by
    rw [← dotProduct_mulVec]
    obtain member | neg_member : M *ᵥ w μ ∈ S ∨ -(M *ᵥ w μ) ∈ S :=
      typeE.mem_or_neg_mem hμ long mem sum_eq norms ne (hM.form_map_map w μ μ) (congruent _)
    · exact zero _ member
    · simpa [degree] using zero _ neg_member
  exact hM.vecMul_ne_zero hj <| eq_zero_of_forall_dotProduct_apply_eq_zero hM.isSimple
    (ne_zero_of_map (f := M.mulVecLin) ne) conjugate

/-- **At most one root over each root.** Let `M` be a coweight embedding, `i` a root of `H'`, and
let `𝒩` consist of `0` and the minuscule coweights `M ρ` of `H` with `i(ρ) = 1`. Let `𝒩` be of
nonabelian type (`IsNonabelianType`), the failure of Deligne's condition: `H` is simple, `𝒩 ≠ {0}`,
and in each nonzero representation of `H` some two elements of the same nonzero degree for a member
of `𝒩` act with nonzero product. Then at most one root of `H` restricts to `i` on the coweights of
`H'`. -/
theorem eq_of_restrict_eq_root
    (nonabelian : H.IsNonabelianType (H.minuscule ∩ M.mulVec '' {ρ | ρ ≠ 0 → H'.degree ρ i = 1}))
    (hα : H.wt α ᵥ* M = H'.wt i) (hβ : H.wt β ᵥ* M = H'.wt i) : α = β := by
  -- Let `α ≠ β`. Both are one on each nonzero member `M μ`, so their angle is not obtuse. It is not
  -- acute, since `β - α` restricts to zero. So the type is `E`.
  by_contra ne
  have value {γ} (hγ : H.wt γ ᵥ* M = H'.wt i) (ρ) : H.degree (M *ᵥ ρ) γ = H'.degree ρ i := by
    rw [degree_eq, dotProduct_mulVec, hγ, degree_eq]
  have isRoot {γ} (hγ : H.wt γ ᵥ* M = H'.wt i) : H.wt γ ≠ 0 :=
    fun zero ↦ root (by simp [← hγ, zero])
  obtain ⟨_, ⟨hμ, μ, one, rfl⟩, μ_ne⟩ := nonabelian.exists_ne_zero
  replace one : H'.degree μ i = 1 := one (ne_zero_of_map (f := M.mulVecLin) μ_ne)
  have nonneg : 0 ≤ H.degree (H.coroot β) α := by
    simpa [value hα, one] using
      (abs_le.1 (abs_degree_sub_degree_coroot_le_one hμ ((value hβ μ).trans one) α)).2
  have perp : H.degree (H.coroot β) α = 0 := nonneg.antisymm' <| le_of_not_gt fun acute ↦ by
    obtain ⟨δ, sum⟩ := exists_wt_eq_add_of_degree_coroot_pos acute
    have zero : H.wt δ = 0 := by_contra fun hδ ↦
      hM.vecMul_ne_zero hδ (by simpa [hα, hβ, add_vecMul] using congr($sum ᵥ* M))
    exact ne (H.eq_of_wt_eq α β (by simp [sum, zero]) (isRoot hα))
  obtain ⟨u, typeE⟩ := nonabelian.exists_isTypeE perp <| by
    rintro _ ⟨-, ρ, one, rfl⟩ ρ_ne
    simp [value hα, value hβ, one (ne_zero_of_map (f := M.mulVecLin) ρ_ne)]
  -- Both roots are two on the image `η` of the coroot of `i`. So `η - α^∨ - β^∨` has the norm
  -- `2 k - 4 u`, where `2 k` is that of `η`, and `2 u ≤ k`.
  let η := M *ᵥ H'.coroot i
  have norm : H.form η η = 2 * H.form η (M *ᵥ μ) := by
    rw [hM.two_mul_form_coroot, one, mul_one]
  have long : 2 * u ≤ H.form η (M *ᵥ μ) := by
    have nonneg := H.form_self_nonneg (η - H.coroot β - H.coroot α)
    rw [typeE.form_sub_coroot (isRoot hα), typeE.form_sub_coroot (isRoot hβ), map_sub,
      Pi.sub_apply, perp, value hα, value hβ, degree_coroot_self root] at nonneg
    linarith
  -- Let `R` be the roots at `60°` from both `α` and `-β`. These roots `γ` have
  -- `⟨γ, α^∨ - β^∨⟩ = 2`. The members of the small set `S` lie in the image of `M`, where `α` and
  -- `β` agree. So the roots are one on distinct members, and `#R ≤ #S`.
  obtain ⟨S, subset, few, sees⟩ :=
    hM.exists_small_forall_root_degree_eq_one root typeE hμ μ_ne norm long
  let R := H.acuteRoots (H.oppositeRoot β) ∩ H.acuteRoots α
  have two (γ) (hγ : γ ∈ R) : H.degree (H.coroot α) γ - H.degree (H.coroot β) γ = 2 := by
    grind [mem_acuteRoots, coroot_oppositeRoot, degree_neg]
  have meets (γ) (hγ : γ ∈ R) : ∃ x ∈ S, H.degree x γ = 1 :=
    sees γ fun zero ↦ by simpa [degree, zero] using two γ hγ
  have distinct (x) (hx : x ∈ S) : {γ | γ ∈ R ∧ H.degree x γ = 1}.Subsingleton := by
    obtain ⟨hx, ρ, rfl⟩ := subset hx
    exact (typeE.subsingleton_degree_eq_one (typeE.form_self_lt hx) (isRoot hα) (isRoot hβ) perp
      (by rw [value hα, value hβ])).anti fun γ hγ ↦ ⟨two γ hγ.1, hγ.2⟩
  have le : #R ≤ #S := card_le_card_of_forall_subsingleton _ meets distinct
  -- But `#R (2 u - N) = 4 u`, against `#S (2 u - N) ≤ 2 u`.
  set N := H.form (M *ᵥ μ) (M *ᵥ μ)
  have root' : H.wt (H.oppositeRoot β) ≠ 0 := by simpa using isRoot hβ
  obtain ⟨r, count⟩ := typeE.exists_card_inter_acuteRoots_eq root'
  obtain rfl : #R = r := count α (isRoot hα) (by simpa [coroot_oppositeRoot])
  refine few.not_gt ?_
  calc 2 * u < 4 * u := by linarith [typeE.pos]
    _ = #R * (2 * u - N) := (typeE.mul_sub_form_self_of_mem_minuscule root' count hμ μ_ne).symm
    _ ≤ #S * (2 * u - N) :=
        mul_le_mul_of_nonneg_right (mod_cast le) (sub_pos.2 (typeE.form_self_lt hμ)).le

end IsCoweightEmbedding

end ChevalleyLattice
