import Lib.Automorphic.FormRing.Generation
import Lib.Automorphic.FormRing.Tangent
import Lib.Complex.Variety.Domination
import New.Shimura.SmallForms.Deformation.Defs
import New.Shimura.SmallForms.SmallRelations

/-!
# Properties of the graphs that survive moving the constants

This file is the algebraic part of the rigidity proof (`Deformation.Defs`): the Hecke
correspondences stay unramified, and bounded over their first point, when the coefficients of their
equations move. Let `Θ = (a, x, G)` list numbers `a` (the *constants*), cusp forms `x ⊇ θ` of weight
`k` for a group `L` on a domain of dimension `N`, and multiples `G_I` of the `k`-th powers of the
Wronskians of `x_(I 0), …, x_(I N)` (`HeckeCoordinates`). The *graph* of a rational automorphism
`b`, here always of bounded denominator (`autDenLE`), is the set of the pairs `(Θ, Θ ∣ b)(y)`,
scaled by `t ^ d` in weight `k d`; think of the curve of the `(j(z), j(p z))`. An integer polynomial
is *small* if a term of a fast growing sequence bounds its *size* (degree and logarithmic
`ℓ¹`-norm). The *moved graph* over `a'` (`IsOnMovedGraph`) consists of the solutions with `θ ≠ 0` of
the small equations of the graph, with `a'` in place of `a`. Here the same small polynomials vanish
at `a'` and `a` (`SameSmallRelations`).

Main results; `Existence` and `Family` use the last two items, with `a'` on an analytic arc:
* Over `a` this is the graph (`IsOnMovedGraph.mem_graph`). The constants include the values of `Θ`
  at enough points to determine a form, so Cramer's rule gives small equations. It is applied to the
  ordinary cone over monomials of one degree in the coordinates (`products`).
* We take `a'` on an arc through `a` that keeps the small equations. Then each solution over `a'`
  has a copy over `a` (`HasCopies`). So where `G_I ≠ 0` the moved graph is unramified over the
  constants and the `x_(I o)`, `o = 0, …, N` (`unramifiedOver`), and the `G_I` transform as powers
  of Wronskians (`det_pow_mul_wronskianPower_eq`).
* If `a'` is near `a` in the usual topology, the `G_I` still bound `θ` times any coordinate, by
  compactness (`exists_norm_product_le`).
-/

open Matrix Set Size Filter Topology
open MvPolynomial hiding funext_iff

namespace HermitianDatum.HeckeCoordinates

variable {n k u : ℕ} {D : HermitianDatum n} {κ : Type} [Fintype κ] {θ : (Fin n → ℝ) → κ → ℂ}
  {Λ σ} {𝓒 : D.HeckeCoordinates Λ k θ σ u} {b : D.autDenLE (σ (u + 300))}

/-! ### Notation

A vector `z : 𝓒.ι → ℂ` has the entries `z ∘ const` (constants, degree `0`), `z ∘ form` (the `x_l`,
degree `1`; those for `θ` are `z ∘ form ∘ f`) and `z ∘ wronskianPower` (the `G_I`, degree
`(N + 1) k + 1`). A pair `w = (z, z')` has `z = w ∘ .inl` and `z' = w ∘ .inr`, and `pair b y` is
`(Θ, Θ ∣ b)(y)`. The set `spread g C` is the common zero set of the integer polynomials of size `g`
that vanish on `C`. The sizes are `2 ^ σ (u + c)`, with `c = 1338` for the equations of the cone
over the products, `1340` for those of the graph, `1370` for a polynomial to be transferred from
`a'` to `a`, and `1420` for the relations that `a'` and `a` share.
-/

/-- The chart of the domain, chosen once and for all. -/
local notation "𝐜" => fixedChart D
/-- The indices of the `x_l` and the `x_l ∣ b` in a pair of vectors. -/
local notation "𝓍" => Sum.map (form 𝓒) (form 𝓒)
/-- The degrees of the coordinates of a pair. -/
local notation "𝒹" => deg 𝓒 ⊕ᵥ deg 𝓒
/-- The forms `x_l` and `x_l ∣ b`. -/
local notation "ξ" => fun y ↦ pair 𝓒 b y ∘ 𝓍
/-- The group `L ∩ b⁻¹ L b`. -/
local notation "Γ" => level 𝓒 ⊓ conjInto b (level 𝓒)
/-- The number `(N + 1) k`. The `G_I` have the degree `ℓ + 1`. -/
local notation "ℓ" => (dim D + 1) * k

variable (𝓒) in
/-- The forms `x_l` and `x_l ∣ b` have degree one. -/
theorem deg_form : (𝒹) ∘ 𝓍 = 1 := funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)

@[simp] theorem weightedSMul_comp_form (t : ℂ) (w) : weightedSMul (𝒹) t w ∘ 𝓍 = t • w ∘ 𝓍 :=
  funext (by simp [weightedSMul])

/-! ### The forms on the graph -/

/-- The group `Γ` has finite index, at most `σ (u + 350)`. -/
theorem index_mem_Icc : (Γ).index ∈ Icc 1 (σ (u + 350)) :=
  index_inf_conjInto_mem_Icc (𝓒.embeds.index_le.trans (by small))
    (by small [𝓒.tested.discrLE.dim_le]) (autDenLE_mono (by small) b.2)

instance : (Γ).FiniteIndex := ⟨ne_of_gt index_mem_Icc.1⟩

/-- The index of `Γ = L ∩ b⁻¹ L b` in `L` is at most `σ (u + 350)`. -/
theorem relIndex_le : (Γ).relIndex 𝓒.level ≤ σ (u + 350) :=
  Subgroup.relIndex_le_index.trans index_mem_Icc.2

/-- All `Θ_i` and `Θ_i ∣ b` are forms for `Γ = L ∩ b⁻¹ L b` with bounded Petersson norm. -/
theorem pair_mem : ∀ i, (𝓒.pair b · i) ∈ D.boundedForms Γ (k * (𝒹) i)
  | .inl i => boundedForms_anti inf_le_left (𝓒.mem_boundedForms i)
  | .inr i => boundedForms_anti inf_le_right
      (b.2.1.slash_mem_boundedForms_conjInto (𝓒.mem_boundedForms i))

/-- The `x_l` and `x_l ∣ b` are forms of weight `k` for `Γ`. -/
theorem form_mem_automorphicForms (o) : (ξ · o) ∈ D.automorphicForms Γ k := by
  simpa [show (𝒹) (𝓍 o) = 1 from congrFun 𝓒.deg_form o] using
    boundedForms_le_automorphicForms (pair_mem (𝓍 o))

/-- For `w` of denominator at most `σ (u + 1270)`, the values at the base point of the translates by
`w` of `Θ` and `Θ ∣ b` are among the constants, as `(Θ ∣ b) ∣ w = Θ ∣ b w`. -/
theorem heckeValue_pair_mem_range (w) (hw : w ∈ D.autDenLE (σ (u + 1270))) :
    ∀ i, D.heckeValue (k * (𝒹) i) (𝓒.pair b · i) w ∈ range 𝓒.a
  | .inl i => ⟨⟨_, 𝓒.translate_base_mem (autDenLE_mono (by small) hw) i⟩, rfl⟩
  | .inr i =>
    have mem := 𝓒.translate_base_mem (autDenLE_mono (by small) (mul_mem_autDenLE b.2 hw)) i
    ⟨⟨_, mem⟩, (heckeValue_slash (f := (𝓒.Θ · i)) hw.1 b).symm⟩

/-- **The forms `ξ = (x, x ∣ b)` separate the orbits of `Γ = L ∩ b⁻¹ L b` within an orbit of `L`.**
If `γ ∈ L` and `ξ(γ y)` is a multiple of `ξ(y)` at some point `y`, then `γ ∈ Γ`, that is,
`b γ b⁻¹ ∈ L`. So `ξ` embeds `Γ \ X`, the graph of `b`. -/
theorem mem_conjInto_of_eq_smul {y} (hy : y ∈ D.domain) (γ) (hγ : γ ∈ 𝓒.level) (t : ℂ)
    (eq : ξ (γ • y) = t • ξ y) : γ ∈ Γ := by
  -- The vectors `x(b γ y)` and `x(b y)` are proportional, so these points lie in one orbit of `L`.
  obtain ⟨aut, N, N_le, hecke⟩ := b.2
  obtain ⟨η, hη, same⟩ := 𝓒.embeds.exists_act_eq_of_slash_eq aut (act_mem_domain γ hy) hy
    fun l ↦ by simpa [pair, translate] using! congrFun eq (.inr l)
  -- The level of `L` exceeds `2 N²` for the denominator `N` of `b`.
  have large : N * N * 2 + 1 ≤ σ (u + 310) := by small
  exact ⟨hγ, hecke.mem_conjInto 𝓒.deep large hη hγ hy same⟩

/-! ### Products that the `G_I ^ 2` bound

The coordinates have different degrees, while the theorems on closures of cones concern forms of one
weight. So, as in a Veronese embedding, map the weighted cone over the graph to an ordinary cone by
monomials of the degree `𝓂` of `G_I ^ 2`. Only monomials bounded by `max |G_I| ^ 2` are taken; then
the closure of the new cone meets `G ^ 2 = 0` in the vertex only, a property that survives small
moves of the constants. Nothing is lost where `θ ≠ 0`, since
`w_i / θ_l ^ d = θ_l ^ (𝓂 - d) w_i / θ_l ^ 𝓂` for a coordinate `w_i` of degree `d`. On a modular
curve `𝓂 = 4 k + 2`, and `θ_l ^ (4 k + 2)`, `θ_l ^ (4 k + 1) (x ∣ b)`, `θ_l ^ (2 k + 1) G_I` and
`G_I ^ 2` occur.
-/

/-- The degree `2 ((N + 1) k + 1)` of `G_I ^ 2`. -/
local notation "𝓂" => 2 * (ℓ + 1)
/-- The indices of the `θ_l` in the first vector. -/
local notation "ϑ" => Sum.inl ∘ form 𝓒 ∘ f 𝓒
/-- The indices of the `G_I` in the first vector. -/
local notation "𝒢" => Sum.inl ∘ wronskianPower 𝓒

variable (𝓒) in
/-- The set of the *products*: the monomials `θ_l ^ q w_i ^ p` in the coordinates of a pair `w`
that have the weighted degree `𝓂 = 2 ((N + 1) k + 1)` of the `G_I ^ 2`, with `p ≤ 𝓂` and `q > 0`,
and the `G_I ^ 2` themselves (`q = 0`). On the graph the latter bound all others
(`products_isBigO`). -/
def products : Set (MvPolynomial (𝓒.ι ⊕ 𝓒.ι) ℤ) :=
  {P | ∃ l i, ∃ q : ℕ, ∃ p ≤ 𝓂, q + (𝒹) i * p = 𝓂 ∧ (0 < q ∨ i ∈ range (𝒢) ∧ p = 2) ∧
    X ((ϑ) l) ^ q * X i ^ p = P}

/-- The vector of the values of the products at a pair `w`. -/
local notation "𝒫(" w ")" => (aeval w ∘ Subtype.val : products 𝓒 → ℂ)
/-- The products, as functions on the domain. -/
local notation "ζ" => fun y ↦ 𝒫(pair 𝓒 b y)
/-- The solutions of the integer equations of size `2 ^ σ (u + 1338)` of `{a} × C`, where `C` is the
cone over `ζ`. -/
local notation "𝒵" => spread (σ.exp 2 (u + 1338)) (Sum.elim (a 𝓒) '' coneOver ζ (domain D))

variable (𝓒) in
/-- The products include each `θ_l ^ q w_i ^ p` of degree `𝓂` with `q > 0` and `p ≤ 𝓂`. -/
theorem mem_products (l i) {q p} (pos : 0 < q) (le : p ≤ 𝓂) (degree : q + (𝒹) i * p = 𝓂) :
    X ((ϑ) l) ^ q * X i ^ p ∈ 𝓒.products :=
  ⟨l, i, q, p, le, degree, .inl pos, rfl⟩

variable (𝓒) in
/-- The powers `θ_l ^ 𝓂` are products. -/
theorem pow_mem_products (l) : X ((ϑ) l) ^ 𝓂 ∈ 𝓒.products := by
  simpa using 𝓒.mem_products l ((ϑ) l) (q := 𝓂) (p := 0) (by simp) zero_le rfl

variable (𝓒) in
/-- Each coordinate `w_i` has a complementary exponent `q`: all `θ_l ^ q w_i` are products. -/
theorem exists_pow_mul_mem_products (i) :
    ∃ q : ℕ, q + (𝒹) i = 𝓂 ∧ ∀ l, X ((ϑ) l) ^ q * X i ∈ 𝓒.products := by
  have le : (𝒹) i ≤ ℓ + 1 := 𝓒.deg_le i
  refine ⟨𝓂 - (𝒹) i, by omega, fun l ↦ ?_⟩
  simpa using 𝓒.mem_products l i (q := 𝓂 - (𝒹) i) (p := 1) (by omega) (by omega) (by omega)

theorem isWeightedHomogeneous_product (o : 𝓒.products) : IsWeightedHomogeneous (𝒹) o.1 𝓂 := by
  obtain ⟨_, l, i, q, p, -, degree, -, rfl⟩ := o
  have deg_θ : (𝒹) ((ϑ) l) = 1 := rfl
  simpa only [← degree, smul_eq_mul, mul_comm ((𝒹) _), deg_θ, mul_one] using!
    ((isWeightedHomogeneous_X ℤ (𝒹) ((ϑ) l)).pow q).mul ((isWeightedHomogeneous_X ℤ (𝒹) i).pow p)

include 𝓒 in
/-- The degree `𝓂` is small. -/
theorem degree_le : 𝓂 ≤ σ (u + 348) := by small [𝓒.embeds.weight_le, 𝓒.tested.dim_domain_le]

theorem polySizeLE_product (o : 𝓒.products) : PolySizeLE (σ.exp 2 (u + 375)) o.1 := by
  -- A product is a monomial `X_j ^ q * X_i ^ p` whose exponents are at most `𝓂`, which is small.
  obtain ⟨_, l, i, q, p, p_le : p ≤ 𝓂, degree : q + _ = 𝓂, -, rfl⟩ := o
  have bound : 𝓂 ≤ σ.exp 2 (u + 348) := σ.le_two_pow_of_le 𝓒.degree_le
  have q_le : q ≤ 𝓂 := by omega
  show PolySizeLE _ (X _ ^ q * X i ^ p)
  small [p_le.trans bound, q_le.trans bound]

variable (𝓒) in
/-- There are at most `σ (u + 1328)` products. -/
theorem finite_products : 𝓒.products.Finite ∧ 𝓒.products.ncard ≤ σ (u + 1328) := by
  -- The numbers `l`, `i` and `p ≤ 𝓂` determine a product.
  let monomial : κ × _ × Iic 𝓂 → MvPolynomial _ ℤ :=
    fun (l, i, p) ↦ X ((ϑ) l) ^ (𝓂 - (𝒹) i * p) * X i ^ p.1
  have subset : 𝓒.products ⊆ range monomial := by
    rintro _ ⟨l, i, q, p, le, degree, -, rfl⟩
    exact ⟨(l, i, ⟨p, le⟩), by rw [Nat.eq_sub_of_add_eq degree]⟩
  refine ⟨(finite_range _).subset subset, ?_⟩
  calc 𝓒.products.ncard ≤ Fintype.card κ * (Fintype.card (𝓒.ι ⊕ 𝓒.ι) * (𝓂 + 1)) := by
        grw [ncard_le_ncard subset, ncard_range_le_card]
        simp
    _ ≤ σ (u + 1328) := by small [𝓒.tested.card_le, 𝓒.card_le, 𝓒.degree_le]

noncomputable instance : Fintype 𝓒.products := 𝓒.finite_products.1.fintype

/-- On the graph a monomial `θ_l ^ q w_i ^ p` of degree `j` is a form of weight `k j` for `Γ`, with
bounded Petersson norm. -/
theorem pow_mul_pow_mem (l i q p) :
    (θ · l) ^ q * (𝓒.pair b · i) ^ p ∈ D.boundedForms Γ (k * (q + (𝒹) i * p)) := by
  simpa [mul_assoc, mul_add, pair, 𝓒.Θ_f] using! mul_mem_boundedForms
    (pow_mem_boundedForms (pair_mem ((ϑ) l)) q) (pow_mem_boundedForms (pair_mem i) p)

variable (𝓒) in
/-- The `G_I ^ 2` are among the products, with the indices `e I`. So the largest of these entries is
the square of the largest `|G_I|`. -/
theorem exists_norm_comp_eq : ∃ e : (Fin (D.dim + 1) → 𝓒.ν) → 𝓒.products,
    ∀ w : _ → ℂ, ‖𝒫(w) ∘ e‖ = ‖w ∘ 𝒢‖ ^ 2 := by
  -- `G_I ^ 2` is the product with `q = 0` and `p = 2`, as `G_I` has degree `𝓂 / 2`.
  have degree (I) : 0 + (𝒹) ((𝒢) I) * 2 = 𝓂 := (zero_add _).trans (mul_comm _ 2)
  have mem (I) : X ((ϑ) (𝓒.J 0)) ^ 0 * X ((𝒢) I) ^ 2 ∈ 𝓒.products :=
    ⟨_, _, 0, 2, by omega, degree I, .inr ⟨mem_range_self I, rfl⟩, rfl⟩
  exact ⟨(⟨_, mem ·⟩), by simp [Function.comp_def, pi_norm_pow]⟩

/-- Let `ζ` be the vector of the monomials of degree `𝓂` in the forms `(Θ, Θ ∣ b)` that `products`
lists; they include the squares of the powers `G_I` of Wronskians. The cusp form `θ_l` has
`|θ_l ^ 𝓂| ≤ C |ζ| ^ 2` in Petersson norms. So `θ_l ^ 𝓂 / ζ` tends to zero at the cusps. -/
theorem pow_isBigO_products_sq (l) : D.peterssonNorm (k * 𝓂) ((θ · l) ^ 𝓂)
    =O[.principal D.domain] (D.peterssonNorm (k * 𝓂) ζ · ^ 2) := by
  -- The `G_I ^ 2` are among the products, so `|θ_l| ≤ C |G| ^ 2 ≤ C |ζ|`.
  obtain ⟨e, norm_eq⟩ := 𝓒.exists_norm_comp_eq
  have squares (y) : ‖D.wronskianPowers k 𝓒.x 𝓒.ω y‖ ^ 2 ≤ ‖ζ y‖ :=
    (norm_eq (𝓒.pair b y)).ge.trans (pi_norm_comp_le ..)
  have decay : D.peterssonNorm k (θ · l) =O[𝓟 D.domain] D.peterssonNorm (k * 𝓂) ζ := by
    -- Both `|G| ^ 2` and `|ζ|` carry the same power of the kernel.
    refine (𝓒.isBigO l).trans (.of_norm_le fun y ↦ ?_)
    grw [peterssonNorm, peterssonNorm, ← squares, Real.norm_of_nonneg (sq_nonneg _)]
    exact le_of_eq (by ring)
  -- Write `θ_l ^ 𝓂 = θ_l ^ (2 ℓ) θ_l ^ 2`. The first factor is bounded.
  have bounded := isBigO_one_of_mem_boundedForms (𝓒.tested.mem_boundedForms l)
  exact ((bounded.pow (2 * ℓ)).mul (decay.pow 2)).congr
    (fun _ ↦ by rw [peterssonNorm_pow, mul_add_one 2, pow_add]) (by simp)

/-- Each monomial `θ_l ^ q w_i ^ p` or `G_I ^ 2` (`products`) in the forms `w = (Θ, Θ ∣ b)`, for a
Hecke map `b`, is `O(max |G_I| ^ 2)` on the domain, where the `G_I` are the powers of Wronskians.
This is the bound that `exists_norm_product_le` extends to the moved graphs. -/
theorem products_isBigO (o : 𝓒.products) :
    (ζ · o) =O[𝓟 D.domain] (‖𝓒.pair b · ∘ 𝒢‖ ^ 2) := by
  obtain ⟨_, l, i, _ | r, p, -, degree, kind, rfl⟩ := o
  · -- If `q = 0`, the product is some `G_I ^ 2`.
    obtain ⟨⟨I, rfl⟩, rfl⟩ := kind.resolve_left (lt_irrefl 0)
    refine .of_norm_le fun y ↦ ?_
    grw [← norm_le_pi_norm (𝓒.pair b y ∘ 𝒢) I]
    simp
  -- Otherwise write the product as `θ_l f`, where the form `f` is bounded in the Petersson norm.
  let f := (θ · l) ^ r * (𝓒.pair b · i) ^ p
  -- In Petersson norms `|θ_l f| = O(|G| ^ 2)`. The weights agree, so this holds in absolute value.
  have weight : k + k * (r + (𝒹) i * p) = k * (ℓ + 1) * 2 := by linear_combination k * degree
  have bound : ((θ · l) * f) =O[𝓟 D.domain] (‖𝓒.pair b · ∘ 𝒢‖ ^ 2) :=
    mul_isBigO_norm_pow (𝓒.isBigO l) (pow_mul_pow_mem l i r p) weight
  exact bound.congr_left (by simp [f, pair, 𝓒.Θ_f, pow_succ', mul_assoc])

/-- The products are cusp forms of weight `k 𝓂` for `Γ`. -/
theorem product_mem (o) : (ζ · o) ∈ D.boundedForms Γ (k * 𝓂) := by
  obtain ⟨_, l, i, q, p, -, degree, -, rfl⟩ := o
  simpa [← degree, pair, 𝓒.Θ_f] using! pow_mul_pow_mem l i q p

/-- The vector `ζ` of the monomials `products` in the forms `(Θ, Θ ∣ b)` immerses the domain in
projective space, at each point `v` of the chart. In particular it has no zero. -/
theorem isProjectiveImmersionAt_products (v) (hv : v ∈ 𝐜.target) :
    IsProjectiveImmersionAt (ζ ∘ 𝐜.point) v := by
  -- Let `θ_l ≠ 0` at `v`. The entries `θ_l ^ (2 ℓ + 1) θ_i` of `ζ` are a multiple of the
  -- immersion `θ`.
  have immersion : IsProjectiveImmersionAt (θ ∘ 𝐜.point) v :=
    𝓒.tested.generatesFormsLocally.toModel.isLocalEmbedding.isProjectiveImmersionAt _ subset_rfl hv
  obtain ⟨l, ne⟩ := Function.ne_iff.1 immersion.ne_zero
  let j (i) : 𝓒.products :=
    ⟨_, 𝓒.mem_products l ((ϑ) i) (q := 2 * ℓ + 1) (p := 1) (by simp) (by omega) rfl⟩
  have multiple (x) : ζ x ∘ j = θ x l ^ (2 * ℓ + 1) • θ x := funext (by simp [j, pair, 𝓒.Θ_f])
  have analytic : AnalyticAt ℂ (ζ ∘ 𝐜.point) v :=
    𝐜.isHolomorphicMap_point.analyticOnNhd_pi (product_mem · |>.1) v hv
  refine immersion.of_refines analytic j ?nonzero (.of_forall fun _ ↦ ?multiple)
  case nonzero => exact (multiple _).trans_ne (smul_ne_zero (pow_ne_zero _ ne) immersion.ne_zero)
  case multiple => exact Submodule.mem_span_singleton.2 ⟨_, (multiple _).symm⟩

/-- **Small integer equations cut out the closure of the cone over the products.** Let `C` be the
cone over the vector `ζ` of the monomials `θ_l ^ q w_i ^ p` and `G_I ^ 2` (`products`) in the forms
`(Θ, Θ ∣ b)`, and `a` the constants. If `(a, x)` solves the integer equations of
`{a} × C` of degree and logarithmic height at most `2 ^ σ (u + 1338)`, then `x` lies in the Zariski
closure of `C`. The bound is lower than that for the graph, so that the equations stay within the
latter when monomials are substituted (`products_mem_spread`). -/
theorem mem_zeroLocus_products {x} (mem : 𝓒.a ⊕ᵥ x ∈ 𝒵) :
    x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver ζ D.domain)) := by
  -- By Cramer's rule `C` is cut out by small equations over the values of the products at test
  -- points. These values are monomials in the constants, so they lie in the following set.
  let A := smallPolyValues (σ.exp 2 (u + 375)) (range 𝓒.a)
  have values (g) (hg : g ∈ D.autDenLE (σ (u + 1270))) (o) :
      D.heckeValue (k * 𝓂) (ζ · o) g ∈ A := by
    let z (i) := D.heckeValue (k * (𝒹) i) (𝓒.pair b · i) g
    have const : range z ⊆ range 𝓒.a := range_subset_iff.2 (𝓒.heckeValue_pair_mem_range g hg)
    have monomial : aeval z o.1 = D.heckeValue (k * 𝓂) (ζ · o) g := by
      simpa only [z, slash, div_eq_inv_mul, pow_mul _ k, ← inv_pow] using!
        (isWeightedHomogeneous_product o).aeval_weightedSMul ..
    exact smallPolyValues_mono le_rfl const
      (mem_smallPolyValues_range.2 ⟨_, polySizeLE_product o, monomial⟩)
  -- There are few products, of small weight, and equations of degree `σ (u + 350 + 216)` cut out
  -- the closure of `C`. Cramer's rule adds `8` to the offset of the number of products.
  have base : D.HasSmallSpecialBasePoint σ (u + 350) :=
    (𝓒.tested.mono le_self_add).toHasSmallSpecialBasePoint
  have degree : σ (u + 350 + 216) ≤ σ.exp 2 (u + 1328) := σ.le_two_pow_of_le (by small)
  have card : Fintype.card 𝓒.products ≤ σ (u + 1328) := by simpa using 𝓒.finite_products.2
  have weight : k * 𝓂 ≤ σ (u + 350) := by small [𝓒.embeds.weight_le, 𝓒.degree_le]
  have immersed : (coneOver ζ D.domain).IsImmersed (D.dim + 1) :=
    𝐜.isImmersed_coneOver base_mem_domain isProjectiveImmersionAt_products
  have cut : (vanishingIdeal ℂ (coneOver ζ D.domain)).IsCutOutBy
      (smallPolysOver (σ.exp 2 (u + 1336)) A _) :=
    base.isCutOutBy_smallPolysOver 𝓒.tested.dimAbsorbs index_mem_Icc.2 weight
      (boundedForms_le_automorphicForms <| product_mem ·) values (τ := σ.exp 2) card degree immersed
  -- So it is enough that `x` solves each of these equations `G`.
  refine cut x fun G zero small ↦ ?_
  -- Over `a`, at an offset larger by `2`, such a `G` is a small equation of `{a} × C`.
  have small_over_a : G ∈ smallPolysOver (σ.exp 2 (u + 1338)) (range 𝓒.a) _ :=
    mem_smallPolyValues_trans small
      (union_subset (forall_mem_image.2 fun _ _ ↦ by unfold A at *; small) (by small))
  exact aeval_eq_zero_of_mem_smallPolysOver mem (e := .inl) (m := .inr) small_over_a
    (fixed := forall_mem_image.2 fun _ _ ↦ rfl) (zero := forall_mem_image.2 zero) (const := rfl)

/-- **From the graph to the cone over the products.** Let `w` solve the integer equations of size
`2 ^ σ (u + 1340)` of the graph, with the constants `a'` (`IsOnMovedGraph`), and let `x` be the
values at `w` of the monomials `products`. Then `(a', x)` solves the integer equations of `{a} × C`
of the smaller size `2 ^ σ (u + 1338)`, where `C` is the cone over these monomials on the graph. So
facts on `C` apply to the moved graphs. -/
theorem products_mem_spread {a' w} (hw : 𝓒.IsOnMovedGraph b a' w) : a' ⊕ᵥ 𝒫(w) ∈ 𝒵 := by
  -- The small polynomial map `ψ` to the constants and products sends the graph into `{a} × C`.
  let ψ := X ∘ .inl ∘ 𝓒.const ⊕ᵥ (Subtype.val : 𝓒.products → _)
  have value : aeval w ∘ ψ = a' ⊕ᵥ 𝒫(w) := funext (by simp [ψ, ← hw.comp_const])
  have size : ∀ o, PolySizeLE (σ.exp 2 (u + 1338)) (ψ o)
    | .inl _ => show PolySizeLE _ (X _) by small
    | .inr o => (polySizeLE_product o).mono (by small)
  rw [← value]
  refine aeval_comp_mem_spread hw.mem_spread size ?_
  rintro _ ⟨t, ht, y, hy, rfl⟩
  -- The point with the scale `t` over `y` goes to `(a, t ^ 𝓂 ζ(y))`.
  refine ⟨t ^ 𝓂 • ζ y, ⟨y, hy, _, pow_ne_zero _ ht, rfl⟩, funext (Sum.rec ?_ fun o ↦ ?_)⟩
  · simp [ψ, weightedSMul, pair]
  · exact ((isWeightedHomogeneous_product o).aeval_weightedSMul ..).symm

/-! ### The constants `a` -/

section Point

variable {w : 𝓒.ι ⊕ 𝓒.ι → ℂ} (hw : 𝓒.IsOnMovedGraph b 𝓒.a w)
include hw

/-- Let `w` solve the integer equations of bounded degree and height of the graph of `b`, with the
given coefficients `a` and `θ ≠ 0` (`IsOnMovedGraph`). Then the vector `𝒫(w)` of the monomials
`θ_l ^ q w_i ^ p` and `G_I ^ 2` in its entries (`products`) is `c ζ(y)` for a number `c ≠ 0` and a
point `y` of the domain (`coneOver`), where `ζ(y)` is the vector of the same monomials in
`(Θ, Θ ∣ b)(y)`. This is the main step to `IsOnMovedGraph.mem_graph`. -/
theorem products_mem_coneOver : 𝒫(w) ∈ coneOver ζ D.domain := by
  -- The products solve the small equations of the cone over `ζ`, so they lie in its closure.
  have solves : 𝓒.a ⊕ᵥ 𝒫(w) ∈ 𝒵 := products_mem_spread hw
  have mem_closure : 𝒫(w) ∈ closure (coneOver ζ D.domain) :=
    zeroLocus_subset_closure product_mem (mem_zeroLocus_products solves)
  have ζ_ne (y) (hy : y ∈ D.domain) : ζ y ≠ 0 :=
    have ⟨v, hv, eq⟩ := 𝐜.bijOn_point.surjOn hy
    eq ▸ (isProjectiveImmersionAt_products v hv).ne_zero
  -- Some product `o = θ_l ^ 𝓂` is not zero at `w`. It decays faster than `ζ`, so the cone is closed
  -- there.
  obtain ⟨l, ne⟩ : ∃ l, w ((ϑ) l) ≠ 0 := Function.ne_iff.1 hw.ne_zero
  let o : 𝓒.products := ⟨_, 𝓒.pow_mem_products l⟩
  have entry_ne : 𝒫(w) o ≠ 0 := by simpa [o] using ne
  have proper : IsSemiproperAt ζ D.domain 𝒫(w) :=
    isSemiproperAt_of_isBigO product_mem (by positivity [𝓒.embeds.pos])
      (by simpa [o, pair, 𝓒.Θ_f] using! pow_isBigO_products_sq l) entry_ne
  exact proper.mem_coneOver_of_mem_closure
    (continuousOn_pi.2 fun i ↦ (product_mem i).1.continuousOn) ζ_ne mem_closure

/-- **Over the given coefficients the moved graph is the graph.** Let `w` solve the integer
equations of bounded degree and height of the graph of `b`, with the given coefficients `a` and
`θ ≠ 0` (`IsOnMovedGraph`). Then `w_i = t ^ d_i (Θ, Θ ∣ b)_i(y)` for a point `y` of the domain and a
number `t ≠ 0`, where `d_i` is the degree of the coordinate `i`. -/
theorem IsOnMovedGraph.mem_graph : w ∈ 𝓒.graph b := by
  -- The products at `w` are proportional to those at a point `y`. Let `w_l ≠ 0` be a coordinate
  -- `θ_l`. Then the product `θ_l ^ 𝓂` is not zero at `y`, and the scale is `t = w_l / θ_l(y)`.
  obtain ⟨y, hy, same : Proportional (ζ y) 𝒫(w)⟩ := products_mem_coneOver hw
  obtain ⟨l, ne : w (.inl (𝓒.form (𝓒.f l))) ≠ 0⟩ := Function.ne_iff.1 hw.ne_zero
  let top : 𝓒.products := ⟨_, 𝓒.pow_mem_products l⟩
  have θ_ne : θ y l ≠ 0 := by
    simpa [top, pair, 𝓒.Θ_f, ne] using same.symm.apply_ne_zero (i := top)
  refine ⟨w ((ϑ) l) / θ y l, div_ne_zero ne θ_ne, y, hy, funext fun i ↦ ?_⟩
  -- The quotient `w_i / w_l ^ d` is the ratio of the products `w_l ^ q w_i` and `w_l ^ (q + d)`,
  -- so it is the same at `y`.
  obtain ⟨q, degree, mem⟩ := 𝓒.exists_pow_mul_mem_products i
  have ratio : w i / w ((ϑ) l) ^ (𝒹) i = 𝓒.pair b y i / θ y l ^ (𝒹) i := by
    simpa [top, pair, 𝓒.Θ_f, ← degree, pow_add, mul_div_mul_left, ne, θ_ne] using!
      same.div_eq ⟨_, mem l⟩ top
  rw [_root_.weightedSMul, div_pow, div_mul_eq_mul_div, mul_div_assoc, ← ratio]
  exact mul_div_cancel₀ _ (pow_ne_zero _ ne)

omit hw

variable {v} (hv : 𝓒.IsTangent b w v)
include hv

/-- **Tangent vectors to the integer equations are tangent to complex equations of low degree.** Let
`R` be a complex polynomial in the coordinates of a pair that vanishes at `(Θ, Θ ∣ b)(y)` for all
`y`. Let it be weighted homogeneous of degree `j ≤ σ (u + 566)`; up to this degree a form is
determined by its values at the Hecke translates of `y₀` that define the numbers `a` (`constants`).
Let its total degree be at most `j + 1`, a bound of its own as the `a_j` have degree zero. Then its
derivative at a point `w` of the graph is zero along each vector `v` that is tangent to the integer
equations of bounded degree and height of the graph (`IsTangent`). -/
theorem IsTangent.derivAlong_eq_zero (hw : w ∈ 𝓒.graph b) {R : MvPolynomial _ ℂ} {j}
    (hR : IsWeightedHomogeneous (𝒹) R j) (weight : j ≤ σ (u + 566))
    (degree : R.totalDegree ≤ j + 1) (zero : ∀ y ∈ D.domain, eval (𝓒.pair b y) R = 0) :
    derivAlong w v R = 0 := by
  -- The values of the forms at points that detect forms are constants. So by Cramer's rule `R` is a
  -- combination of small homogeneous equations `G` with coefficients in `ℤ[a]`.
  let E := {G ∈ smallPolysOver (σ.exp 2 (u + 1340)) (range 𝓒.a) _ |
    G.IsWeightedHomogeneous (𝒹) j ∧ ∀ y ∈ D.domain, eval (𝓒.pair b y) G = 0}
  have spanned : R ∈ Submodule.span ℂ E :=
    have detects := (𝓒.tested.mono (u.le_add_right 350)).detectsForms_mul 𝓒.tested.dimAbsorbs
      index_mem_Icc.2 (k := k) (by small [𝓒.embeds.weight_le]) weight
    detects.mem_span_relations (boundedForms_le_automorphicForms <| 𝓒.pair_mem ·)
      heckeValue_pair_mem_range (τ := σ.exp 2) (𝓒.card_le.trans (σ.mono (by omega))) hR
      (σ.le_two_pow_of_le (degree.trans (by small))) zero
  -- Each `G` vanishes on the cone over the graph, being homogeneous. So `v` is tangent to it.
  have slope (G) (hG : G ∈ E) : derivAlong w v G = 0 := by
    obtain ⟨small, homogeneous, zero⟩ := hG
    refine hv.derivAlong_eq_zero_of_mem_smallPolysOver hw small
      (fun z hz ↦ (isOnMovedGraph_of_mem_graph hz).comp_const) ?_
    rintro _ ⟨t, -, y, hy, rfl⟩
    exact (homogeneous.aeval_weightedSMul ..).trans (mul_eq_zero_of_right _ (zero y hy))
  exact LinearMap.eqOn_span (g := 0) slope spanned

/-- A tangent vector to the graph is zero if its entries at the forms `ξ = (x, x ∣ b)` of weight `k`
are zero. -/
theorem IsTangent.eq_zero_of_comp_form_eq_zero (hw : w ∈ 𝓒.graph b) (zero : v ∘ 𝓍 = 0) : v = 0 := by
  obtain ⟨t, ht, y, hy, rfl⟩ := id hw
  -- Near `y` the coordinate `i` is a quotient `F(ξ) / g(ξ)`: an equation `R` of small degree.
  ext i
  obtain ⟨g, hg, g_ne, quotient⟩ := 𝓒.embeds.1.exists_mul_eq_eval
    form_mem_automorphicForms (⟨.inl ·, rfl⟩) hy (mem_conjInto_of_eq_smul hy) ((𝒹) i)
  obtain ⟨F, hF, mul_eq⟩ := quotient _ (boundedForms_le_automorphicForms (𝓒.pair_mem i))
  set d := 2 * (Γ).relIndex 𝓒.level + (𝒹) i
  rw [mul_add, two_mul ((𝒹) i), ← add_assoc] at hF
  let R := rename 𝓍 g * X i - rename 𝓍 F
  have hR : IsWeightedHomogeneous (𝒹) R (d + (𝒹) i) :=
    .sub (.mul (.rename (𝓒.deg_form ▸ hg)) (isWeightedHomogeneous_X ..))
      (.rename (𝓒.deg_form ▸ hF))
  have weight : d + (𝒹) i ≤ σ (u + 566) := by
    unfold d
    grw [𝓒.relIndex_le, 𝓒.deg_le i]
    small [𝓒.tested.dim_domain_le, 𝓒.embeds.weight_le]
  have degree : R.totalDegree ≤ d + (𝒹) i + 1 := by
    grw [totalDegree_sub, totalDegree_mul, totalDegree_rename_le, totalDegree_rename_le,
      hg.totalDegree_le, hF.totalDegree_le, totalDegree_X]
    omega
  -- As `v` is zero at `ξ`, the derivative of `R` along `v` is `g(t ξ(y)) v_i = t ^ d g(ξ(y)) v_i`.
  have slope := hv.derivAlong_eq_zero hw hR weight degree (by simpa [R, eval_rename, sub_eq_zero])
  simpa [R, derivAlong_mul, derivAlong_rename, zero, eval_rename, hg.eval_smul,
    ht, g_ne] using slope

omit hv

/-- **The graph to first order.** At a point `w` of the graph there is a matrix `M` with `N + 1`
columns and a row for each of the forms `ξ = (x, x ∣ b)` of weight `k`, their first jets. Up to one
factor `c`, the entries `G_I` and `G_I ∣ b` of `w` are the `k`-th powers of the minors of `M` in the
rows `x_I` and `x_I ∣ b`. The entries `ξ` of `w`, and those of each tangent vector, are a linear
combination of the columns of `M`. -/
theorem exists_jetMatrix (hw : w ∈ 𝓒.graph b) : ∃ (M : _ → Fin (D.dim + 1) → ℂ) (c : ℂ),
    (∀ I, w (.inl (𝓒.wronskianPower I)) = c * (of (M ∘ .inl ∘ I)).det ^ k ∧
      w (.inr (𝓒.wronskianPower I)) = c * (of (M ∘ .inr ∘ I)).det ^ k) ∧
    ∀ v, v = w ∨ 𝓒.IsTangent b w v → ∃ τ, v ∘ 𝓍 = of M *ᵥ τ := by
  obtain ⟨t, ht, y, hy, rfl⟩ := id hw
  refine ⟨fun o ↦ 𝐜.firstJet (ξ · o) y, t ^ (ℓ + 1) * 𝓒.ω, fun I ↦ ?_, ?_⟩
  · -- The minors are the Wronskians `W_I` at `y`, and `G_I = ω W_I ^ k` in both vectors.
    rw [mul_assoc, mul_assoc]
    constructor
    · exact congrArg _ (𝓒.Θ_wronskianPower y I)
    · exact congrArg _ (translate_wronskianPower b.2.1 hy I)
  rintro v (rfl | hv)
  · -- The point is `t` times the value `ξ(y)`, the first column.
    rw [weightedSMul_comp_form]
    exact ⟨Pi.single 0 t, funext fun _ ↦ by simp [mulVec, Chart.firstJet, mul_comm]⟩
  -- The forms `ξ` embed the graph. So the first jets span the tangent space of their homogeneous
  -- relations `P` of a small degree `d`, and it is enough that `v` is tangent to these.
  refine GeneratesForms.exists_eq_firstJet_mulVec (θ := ξ) (e := .inl) 𝓒.embeds.1 inf_le_left
    form_mem_automorphicForms hy (mem_conjInto_of_eq_smul hy) 𝐜 ht fun d le P hP zero ↦ ?_
  show derivAlong (t • ξ y) (v ∘ 𝓍) P = 0
  have d_le : d ≤ σ (u + 566) :=
    le.trans (by small [𝓒.relIndex_le (b := b), 𝓒.tested.discrLE.dim_le])
  have degree : (rename 𝓍 P).totalDegree ≤ d + 1 := by
    grw [totalDegree_rename_le, hP.totalDegree_le, d.le_succ]
  rw [← weightedSMul_comp_form, ← derivAlong_rename]
  exact hv.derivAlong_eq_zero hw (.rename (𝓒.deg_form ▸ hP)) d_le degree
    fun x hx ↦ (eval_rename ..).trans (zero x hx)

end Point

/-! ### Constants near `a` -/

variable (𝓒) in
/-- **One bound on all moved graphs.** Let `w` solve the equations of the graph of a Hecke map, with
coefficients `a'` near the true ones `a` (`IsOnMovedGraph`). Then each product `θ_l ^ q w_i ^ p` of
the degree of `G_I ^ 2` (`products`) is at most `C |G| ^ 2`, with `|G|` the largest `|G_I|` in the
first vector and one number `C` for all such `w`. For `p = 1` this bounds the second vector by the
first (`exists_continuousOn_norm_le`). For `q = 1` and the forms `x_l` it expresses negative
curvature (`IsFamily.exists_uniform_bound`). -/
theorem exists_norm_product_le : ∃ C > 0, ∀ᶠ a' in 𝓝 𝓒.a, ∀ b w, 𝓒.IsOnMovedGraph b a' w →
    ∀ P ∈ 𝓒.products, ‖aeval w P‖ ≤ C * ‖w ∘ 𝒢‖ ^ 2 := by
  -- Let `e` list the products `G_I ^ 2`, and let `Z b` be the solutions of the small equations of
  -- `{a} × cone b`, for the cone over the products of `(Θ, Θ ∣ b)`.
  obtain ⟨e, norm_eq⟩ := 𝓒.exists_norm_comp_eq
  let P (b y) := 𝒫(𝓒.pair b y)
  let cone (b) := coneOver (P b) D.domain
  let Z (b) := spread (σ.exp 2 (u + 1338)) (Sum.elim 𝓒.a '' cone b)
  have scales (b) : ∀ t ≠ (0 : ℂ), ∀ x ∈ cone b, t • x ∈ cone b :=
    fun t ht _ ⟨y, hy, above⟩ ↦ ⟨y, hy, above.smul ht⟩
  -- Over `a` a solution lies in the closure of the cone, where the `G_I ^ 2` still bound all
  -- products. So only the vertex has `x ∘ e = 0`.
  have vertex (b x) (mem : 𝓒.a ⊕ᵥ x ∈ Z b) (zero : x ∘ e = 0) : x = 0 := by
    ext o
    have bound : (P b · o) =O[𝓟 D.domain] (P b · ∘ e) :=
      .of_norm_right (by simpa only [P, norm_eq] using products_isBigO o)
    exact eq_zero_of_mem_zeroLocus product_mem bound
      (mem_zeroLocus_products mem) zero
  -- Hence the entries `x ∘ e` bound `x`, uniformly for constants near `a`.
  obtain ⟨C, pos, near⟩ : ∃ C > 0, ∀ᶠ a' in 𝓝 𝓒.a, ∀ b x, a' ⊕ᵥ x ∈ Z b → ‖x‖ ≤ C * ‖x ∘ e‖ :=
    exists_norm_le_mul_norm_comp vertex scales
  refine ⟨C, pos, near.mono fun a' le b w hw Q hQ ↦ ?_⟩
  calc ‖aeval w Q‖ ≤ ‖𝒫(w)‖ := norm_le_pi_norm 𝒫(w) ⟨Q, hQ⟩
    _ ≤ C * ‖𝒫(w) ∘ e‖ := le b _ (products_mem_spread hw)
    _ = C * ‖w ∘ 𝒢‖ ^ 2 := by rw [norm_eq]

/-! ### Constants on an arc -/

section Copies

variable {a' : 𝓒.constants → ℂ}

/-- **Points of moved graphs pass to vectors with the same relations.** Let the same integer
polynomials of degree and logarithmic height at most `2 ^ σ (u + 1370)` vanish at `x` and `x'`. Let
the entries `x ∘ m` solve the equations of the graph of `b` with the constants `a'`
(`IsOnMovedGraph`), and let `a'` be the entries `x ∘ e`. Then `x' ∘ m` solves them with the
constants `a'' = x' ∘ e`, if these behave like `a` (`HasCopies`). -/
theorem isOnMovedGraph_of_sameSmallRelations {ι : Type} {x x' : ι → ℂ} {a''}
    (alike : SameSmallRelations (σ.exp 2 (u + 1370)) (pairs x x')) (m : 𝓒.ι ⊕ 𝓒.ι → ι)
    (h : 𝓒.IsOnMovedGraph b a' (x ∘ m)) {e} (const : x ∘ e = a') (const' : x' ∘ e = a'')
    (copies : 𝓒.HasCopies a'') : 𝓒.IsOnMovedGraph b a'' (x' ∘ m) where
  mem_spread := ((alike.comp m).mem_spread_iff (by small)).1 h.mem_spread
  comp_const := funext fun j ↦
    -- The constant `j` of `x ∘ m` is the entry `e j` of `x`, so the same holds for `x'`.
    have same : x (m (.inl (𝓒.const j))) = x (e j) := congrFun (h.comp_const.trans const.symm) j
    ((alike.eq_iff_eq ⟨_, rfl⟩ ⟨_, rfl⟩).1 same).trans (congrFun const' j)
  ne_zero zero := h.ne_zero (funext fun l ↦ (alike.eq_zero_iff ⟨m _, rfl⟩).2 (congrFun zero l))
  copies := copies

/-- **Transfer from `a'` to `a`.** Put `a'` for the constants `a` in the equations of the graph of
`b`, where `a'` behaves like `a` (`HasCopies`, a field of `IsOnMovedGraph`, proved on arcs in
`eventually_hasCopies`). Let the columns of `w` be a solution and `m ≤ N + 1` vectors tangent there.
Then there is such a matrix `w'` at a point of the graph itself, a *copy*, whose entries satisfy the
same integer equations of degree and logarithmic height at most `2 ^ σ (u + 1370)`. So algebraic
properties of the graph and its tangent spaces pass to `w`. -/
theorem exists_copy {m} (le : m ≤ D.dim + 1) {w : _ → Fin (m + 1) → ℂ}
    (point : 𝓒.IsOnMovedGraph b a' (w · 0))
    (tangent : ∀ p : Fin m, 𝓒.IsTangent b (w · 0) (w · p.succ)) :
    ∃ w' : _ → _ → ℂ, SameSmallRelations (σ.exp 2 (u + 1370)) (pairs w.uncurry w'.uncurry) ∧
      (w' · 0) ∈ 𝓒.graph b ∧ ∀ p : Fin m, 𝓒.IsTangent b (w' · 0) (w' · p.succ) := by
  obtain ⟨entries, const, alike⟩ := point.copies m le w.uncurry point.comp_const
  let w' := entries.curry
  -- The column `0` of `w'` lies on the moved graph over `a`, which is the graph.
  have point' : 𝓒.IsOnMovedGraph b 𝓒.a (w' · 0) :=
    isOnMovedGraph_of_sameSmallRelations alike (·, 0) point
      (by exact point.comp_const) const hasCopies_self
  have card : Fintype.card (𝓒.ι ⊕ 𝓒.ι) ≤ σ (u + 1340) := 𝓒.card_le.trans (by small)
  have tangent' (p : Fin m) : 𝓒.IsTangent b (w' · 0) (w' · p.succ) :=
    (alike.isTangentToFibre_iff (σ.le_two_pow_of_le card) (·, 0) (·, p.succ)).1 (tangent p)
  exact ⟨w', alike, point'.mem_graph, tangent'⟩

/-- **Transfer along an arc.** Move the constants `a` in the equations of the graphs on a
holomorphic curve `γ` on which the same integer polynomials of degree and logarithmic height at most
`2 ^ σ (u + 1420)` vanish. For `s` near `0`, the solutions over `γ s` and their tangent vectors
satisfy the same equations of a smaller size as some solutions and tangent vectors over `a`
(`HasCopies`). -/
theorem eventually_hasCopies {γ} (arc : IsArc (σ.exp 2 (u + 1420)) ∅ 𝓒.a γ) :
    ∀ᶠ s in 𝓝 0, 𝓒.HasCopies (γ s) := by
  -- Fix the number `m + 1` of columns. The matrices have few entries.
  refine (finite_le_nat _).eventually_all.2 fun m (le : m ≤ D.dim + 1) ↦ ?_
  have entries : Fintype.card ((𝓒.ι ⊕ 𝓒.ι) × Fin (m + 1)) ≤ σ (u + 1370) := by
    grw [Fintype.card_prod, 𝓒.card_le, Fintype.card_fin, le]
    small [𝓒.tested.dim_domain_le]
  exact (arc.mono (by small)).tendsto_nhdsWithin_spread
    (eventually_exists_sameSmallRelations (τ := σ.exp 2) _ entries)

variable {w : 𝓒.ι ⊕ 𝓒.ι → ℂ} (hw : 𝓒.IsOnMovedGraph b a' w)

namespace IsOnMovedGraph

include hw

/-- A point `w` of a moved graph has a copy `w'` on the graph: the same integer polynomials of size
`2 ^ σ (u + 1370)` vanish at both. -/
theorem exists_mem_graph :
    ∃ w' ∈ 𝓒.graph b, SameSmallRelations (σ.exp 2 (u + 1370)) (pairs w' w) := by
  -- Copy the matrix with the single column `w`; it has no tangent vectors.
  obtain ⟨w', alike, mem, -⟩ := exists_copy zero_le (w := (![w ·])) hw nofun
  have column : SameSmallRelations (σ.exp 2 (u + 1370)) (pairs w (w' · 0)) := alike.comp (·, 0)
  exact ⟨_, mem, by simpa only [swap_image_pairs] using column.swap⟩

/-- At each solution of the equations of the graph with other constants (`IsOnMovedGraph`), some
entry `G_I` of the first vector, which stands for a power of a Wronskian, is not zero. -/
theorem exists_ne_zero : ∃ I, w ((𝒢) I) ≠ 0 := by
  -- At a copy on the graph `G_I = t ^ (ℓ + 1) ω W_I ^ k`, and some `W_I` is not zero as `x` embeds.
  obtain ⟨_, ⟨t, ht, y, hy, rfl⟩, alike⟩ := hw.exists_mem_graph
  obtain ⟨I, etale⟩ := 𝓒.embeds.exists_wronskian_ne_zero 𝐜 y hy
  exact ⟨I, (alike.eq_zero_iff ⟨_, rfl⟩).not.1
    (mul_ne_zero (pow_ne_zero _ ht) (mul_ne_zero 𝓒.ω_ne_zero (pow_ne_zero k etale)))⟩

/-- **Coordinate maps between graphs survive a change of the constants.** Let `z ↦ z ∘ m` map the
graph of `b` into that of `b'`. If `w` solves the equations of the first with the constants `a'`
(`IsOnMovedGraph`), then `w ∘ m` solves those of the second with the same constants. -/
theorem comp {b' m} (maps : ∀ z ∈ 𝓒.graph b, z ∘ m ∈ 𝓒.graph b') :
    𝓒.IsOnMovedGraph b' a' (w ∘ m) := by
  -- Apply `m` to a copy `w'` on the graph, and transfer the result back to `w`.
  obtain ⟨w', mem, alike⟩ := hw.exists_mem_graph
  exact isOnMovedGraph_of_sameSmallRelations alike m (isOnMovedGraph_of_mem_graph (maps w' mem))
    (isOnMovedGraph_of_mem_graph mem).comp_const hw.comp_const hw.copies

/-- The first vector of a point of a moved graph over `a'` lies in the fibre over `a'`. -/
theorem left_mem : w ∘ .inl ∈ 𝓒.fibre a' := by
  -- The map `(z, z') ↦ (z, z)` sends the graph of `b` into that of the identity.
  have maps : ∀ z ∈ 𝓒.graph b, z ∘ (.inl ⊕ᵥ .inl) ∈ 𝓒.graph 1 := by
    rintro _ ⟨t, ht, y, hy, rfl⟩
    exact ⟨t, ht, y, hy, by simp [pair, weightedSMul_sumElim, Sum.comp_elim, translate_one hy]⟩
  simpa only [Sum.comp_elim] using! hw.comp maps

omit hw in
/-- The moved graph of `b⁻¹` is the mirror image of that of `b`: if `(z, z')` lies on the second,
then `(z', z)` lies on the first. -/
theorem swap {z z'} (hw : 𝓒.IsOnMovedGraph b a' (z ⊕ᵥ z')) : 𝓒.IsOnMovedGraph b⁻¹ a' (z' ⊕ᵥ z) := by
  rw [← Sum.elim_swap]
  refine hw.comp ?_
  -- The mirror image of `(Θ, Θ ∣ b)` is `(Θ ∣ g, Θ ∣ b⁻¹ g)` with `g = b`.
  rintro _ ⟨t, ht, y, hy, rfl⟩
  simpa [← map_mul_ratCast, pair, weightedSMul_sumElim, translate_one hy] using
    weightedSMul_mem_graph t ht _ (𝓒.translate_mem_graph (b := b⁻¹) b.2.1 hy)

end IsOnMovedGraph

include hw in
/-- **The moved graph is unramified over `N + 1` forms with nonzero Wronskian.** Let `w = (z, z')`
solve the equations of the graph of `b` with other coefficients `a'` (`IsOnMovedGraph`). Let the
entry `G_I` of `z`, which stands for a power of the Wronskian of `x_(I 0), …, x_(I N)`, be nonzero.
A vector tangent to these equations at `w` is zero if its entries at the coefficients and at
`x_(I 0), …, x_(I N)` in the first vector vanish. -/
theorem unramifiedOver {I} (ne : w (.inl (𝓒.wronskianPower I)) ≠ 0) :
    UnramifiedOver (σ.exp 2 (u + 1340)) (𝓒.graph b) (.inl ∘ 𝓒.const ⊕ᵥ .inl ∘ 𝓒.form ∘ I) w := by
  -- It is enough to treat a copy `(w', v')` on the graph.
  intro v ⟨solves, zero⟩
  have hv : 𝓒.IsTangent b w v := ⟨solves, congr($zero ∘ .inl)⟩
  obtain ⟨w', alike, mem, tangent⟩ :=
    exists_copy (m := 1) le_add_self (w := fun i ↦ ![w i, v i]) hw (by simpa)
  have zeros (i p) : w' i p = 0 ↔ ![w i, v i] p = 0 := (alike.eq_zero_iff ⟨(i, p), rfl⟩).symm
  suffices (w' · 1) = 0 from funext fun i ↦ (zeros i 1).1 (congrFun this i)
  -- The entries of `v'` at the forms are `M τ`. The rows `I` of `M` are independent and kill `τ`.
  obtain ⟨M, c, minors, columns⟩ := exists_jetMatrix mem
  obtain ⟨τ, jet : (w' · 1) ∘ 𝓍 = of M *ᵥ τ⟩ := columns _ (.inr (tangent 0))
  have copy_ne : c * (of (M ∘ .inl ∘ I)).det ^ k ≠ 0 := (minors I).1 ▸ (zeros _ 0).not.2 ne
  have etale : (of (M ∘ .inl ∘ I)).det ≠ 0 :=
    ne_zero_pow 𝓒.embeds.pos.ne' (right_ne_zero_of_mul copy_ne)
  have kills : of (M ∘ .inl ∘ I) *ᵥ τ = 0 := funext fun l ↦
    (congrFun jet (.inl (I l))).symm.trans ((zeros _ 1).2 (congrFun zero (.inr l)))
  obtain rfl : τ = 0 := eq_zero_of_mulVec_eq_zero etale kills
  exact (tangent 0).eq_zero_of_comp_form_eq_zero mem (jet.trans (mulVec_zero _))

/-- **The `G_I` transform as powers of Wronskians.** Let the columns of `w` be a solution of the
equations of the graph `(Θ, Θ ∣ b)` with other constants, and `N` vectors tangent there. Let `A` be
the minor in the rows of the coordinates `x_(I' 0), …, x_(I' N)`, and `B` that in the rows of
`x_(I 0) ∣ b, …, x_(I N) ∣ b`; these stand for Wronskians. Then `B ^ k G_I' = A ^ k (G_I ∣ b)` at
the point. So the ratio of the `k`-th power of a minor to its `G` is the same for all `I` and both
vectors. -/
theorem det_pow_mul_wronskianPower_eq (w : _ → Fin (D.dim + 1) → ℂ)
    (point : 𝓒.IsOnMovedGraph b a' (w · 0))
    (tangent : ∀ p : Fin D.dim, 𝓒.IsTangent b (w · 0) (w · p.succ)) (I I') :
    (of (w ∘ .inr ∘ 𝓒.form ∘ I)).det ^ k * w (.inl (𝓒.wronskianPower I')) 0 =
      (of (w ∘ .inl ∘ 𝓒.form ∘ I')).det ^ k * w (.inr (𝓒.wronskianPower I)) 0 := by
  -- Both sides are values of small polynomials `Q` in the entries. So pass to a copy on the graph.
  let Q (L i) :=
    ((mvPolynomialX (𝓒.ι ⊕ 𝓒.ι) _ ℤ).submatrix L id).det ^ k * X (i, (0 : Fin (D.dim + 1)))
  have value (w : _ → _ → ℂ) (L i) : aeval w.uncurry (Q L i) = (of (w ∘ L)).det ^ k * w i 0 := by
    simp [Q, AlgHom.map_det, submatrix, Matrix.map, Function.comp_def]
  have ⟨dim_le, k_le⟩ : D.dim ≤ (σ.exp 2).dim (u + 340) ∧ k ≤ (σ.exp 2).dim (u + 340) :=
    ⟨show _ ≤ σ _ by small [𝓒.tested.dim_domain_le], 𝓒.embeds.weight_le⟩
  have size (L i) : PolySizeLE (σ.exp 2 (u + 360)) (Q L i) := by
    unfold Q
    small
  obtain ⟨w', alike, mem, tangent⟩ := exists_copy le_self_add point tangent
  have same (L i L' i') :
      aeval w.uncurry (Q L i - Q L' i') = 0 ↔ aeval w'.uncurry (Q L i - Q L' i') = 0 :=
    sameSmallRelations_pairs_iff_aeval_eq_zero.1 alike _ (by small)
  simp only [map_sub, value, sub_eq_zero] at same
  rw [same]
  -- Its rows of degree one are those of the matrix `M` of first jets, times one matrix `τ`.
  obtain ⟨M, c, minors, columns⟩ := exists_jetMatrix mem
  choose τ column using fun p ↦ columns (w' · p) (p.cases (.inl rfl) (.inr <| tangent ·))
  have minor (L) : (of (w' ∘ 𝓍 ∘ L)).det = (of (M ∘ L)).det * (of τ)ᵀ.det := by
    rw [← det_mul]
    exact congrArg det (ext fun o p ↦ congrFun (column p) (L o))
  -- So both sides are `c` times the `k`-th power of `det τ` and two minors of `M`.
  have left : (of (w' ∘ .inl ∘ 𝓒.form ∘ I')).det = _ := minor (.inl ∘ I')
  have right : (of (w' ∘ .inr ∘ 𝓒.form ∘ I)).det = _ := minor (.inr ∘ I)
  rw [left, right, (minors I').1, (minors I).2]
  ring

end Copies

end HermitianDatum.HeckeCoordinates
