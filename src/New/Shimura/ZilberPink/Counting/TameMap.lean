import Lib.Growth.Exponential
import Lib.Optimal.Projective.Dimension
import New.Shimura.ZilberPink.Counting.SemiRational

/-!
# Tame maps to projective space, and their subvarieties

This file counts nothing itself. It defines what a projective model must satisfy (`IsTameOn`) for
the point count of `SemiRational` to apply to all its subvarieties, uniformly in their degree;
`TameOnSiegelSet` proves this for Shimura varieties. A model `P` (`QuasiProjectiveModel`) is a
subset `X = P.carrier` of a real vector space with homogeneous coordinates `θ = P.coords`, and `𝔉`
is a subset. A *tame set* (`IsTameSet`), like a sub-Pfaffian set, is a polynomial image of a zero
set in a Khovanskii chain. It has a *degree*, and a *format* that bounds the number of variables.
`A₀` is a *tame limit* in `A` (`IsTameLimit d c A₀ A`) if any finite subset of `A₀` is covered by
`d` tame sets of degree `d` and format `c` that miss a given compact set disjoint from `A`. The map
`θ` is *tame* over `𝔉` if the lines `ℂ θ(x)` over `𝔉` are a tame limit in all such lines; see
`IsTameOn` for the picture.

Main result (`IsCutOut.isTameLimit`): if `θ` is tame over `𝔉` and `V` is cut out in degree `δ`, then
`V ∩ 𝔉` is a tame limit in `V` of degree polynomial in `δ`, being a projection of the zeros of its
equations on the lines. `Incidence` uses this to count optimal points. For mixed Shimura varieties,
tameness also passes to rational changes of the point (`IsTameOn.comp`) and to continuous locally
uniform limits of maps (`IsTameOn.of_tendsto`). The growth scale `σ` is explained in
`ControlledArea`.

Reference: Habegger, Pila 2014, Cor. 7.2, on a model; the rest routine.
-/

open Khovanskii Set Filter Topology

/-! ### Tame maps to projective space -/

namespace Khovanskii

open Module

variable {X Y κ κ' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype κ]

/-- The pairs `(x, u)` of a point `x ∈ S` and a vector `u` on the line `ℂ θ(x)`. Where `θ` is not
zero they form the pull-back of the tautological line bundle on projective space. -/
def tautologicalLines (θ : X → κ → ℂ) (S : Set X) : Set (X × (κ → ℂ)) :=
  {z | z.1 ∈ S ∧ z.2 ∈ ℂ ∙ θ z.1}

/-- An effective substitute for the o-minimal definability of a map `θ` from `Ω` to projective space
on a fundamental set `Ω₀`. The pairs `(x, u)` with `x ∈ Ω₀` and `u ∈ ℂ θ(x)` are a tame limit in
those with `x ∈ Ω`: for each compact set `K` of other pairs, any finite set of them is covered by
at most `α` tame sets of degree `α` and format `c` disjoint from `K`. The notion does not depend on
the choice of homogeneous coordinates.

Think of `θ = (1, j)` on the upper half plane `Ω` and a fundamental domain `Ω₀`. The pairs over `Ω`
are not tame, as `j = 0` has infinitely many solutions. But at most `α` tame sets of such pairs,
over thin vertical strips, cover the pairs over `Ω₀`, and they miss every `K`. The count takes for
`K` small spheres about the points to be counted. That the tame sets may depend on `K` matters for
limits of maps. -/
def IsTameOn (α c : ℕ) (θ : X → κ → ℂ) (Ω₀ Ω : Set X) : Prop :=
  IsTameLimit α c (tautologicalLines θ Ω₀) (tautologicalLines θ Ω)

variable {θ : X → κ → ℂ} {Ω₀ Ω₁ Ω Ω' : Set X} {σ : GrowthScale} {α α' c c' s : ℕ}

/-- A tame map is tame of any larger degree and format, over a smaller set in a larger one. -/
theorem IsTameOn.mono (h : IsTameOn α c θ Ω₀ Ω) (degree : α ≤ α') (format : c ≤ c')
    (left : Ω₁ ⊆ Ω₀) (right : Ω ⊆ Ω') : IsTameOn α' c' θ Ω₁ Ω' :=
  (IsTameLimit.mono h degree format).of_subset
    (fun _ => .imp_left (left ·)) fun _ => .imp_left (right ·)

/-- Tameness does not depend on the linear coordinates of the point. -/
theorem IsTameOn.of_comp [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : Y ≃L[ℝ] X)
    (h : IsTameOn α c (θ ∘ L) (L ⁻¹' Ω₀) (L ⁻¹' Ω)) :
    IsTameOn α c θ Ω₀ Ω := by
  simpa [IsTameOn, tautologicalLines] using IsTameLimit.preimage h (L.symm.prodCongr (.refl ..))

/-- A map that is tame of degree `σ s` over each of at most `σ s` sets is tame of degree `σ (s + 1)`
over a set that they cover. -/
theorem IsTameOn.of_cover {ι : Type} {𝒞 : Set ι} {U : ι → Set X}
    (h : ∀ k ∈ 𝒞, IsTameOn (σ s) c θ (U k) Ω) (card : 𝒞.encard ≤ σ s)
    (cover : ∀ x ∈ Ω₀, ∃ k ∈ 𝒞, x ∈ U k) : IsTameOn (σ (s + 1)) c θ Ω₀ Ω := by
  refine IsTameLimit.of_cover h card fun z ⟨mem, line⟩ => ?_
  obtain ⟨k, hk, mem⟩ := cover _ mem
  exact ⟨k, hk, mem, line⟩

/-- Only the lines of `θ` matter. Let `T` be a vector space of functions `v` with `v θ` tame, and
let them have no common zero in `Ω₀`. Then `θ` is tame. -/
theorem IsTameOn.of_smul (T : Submodule ℂ (X → ℂ)) (tame : ∀ v ∈ T, IsTameOn α c (v • θ) Ω₀ Ω)
    (ne : ∀ x ∈ Ω₀, ∃ v ∈ T, v x ≠ 0) : IsTameOn α c θ Ω₀ Ω := by
  -- As `T` is no finite union of proper subspaces, some `v` has no zero under the given finite set
  -- `P` of pairs. The lines of `v θ` contain `P`, and lie in the lines of `θ`.
  intro K hK compact P hP finite
  have := finite.to_subtype
  obtain ⟨v, hv, ne⟩ : ∃ v ∈ T, ∀ z : P, v (Prod.fst z.val) ≠ 0 :=
    Dual.exists_forall_mem_ne_zero_of_forall_exists T (fun z : P => .proj (Prod.fst z.val))
      fun z => ne _ (hP z.2).1
  have contains : P ⊆ tautologicalLines (v • θ) Ω₀ := fun z hz =>
    (hP hz).imp_right ((Submodule.span_singleton_smul_eq (ne ⟨z, hz⟩).isUnit _).ge ·)
  have subset : tautologicalLines (v • θ) Ω ⊆ tautologicalLines θ Ω :=
    fun z => .imp_right (Submodule.span_singleton_smul_le ℂ (v z.1) (θ z.1) ·)
  exact tame v hv K (hK.trans (compl_subset_compl.2 subset)) compact P contains finite

/-- Tameness survives a rational change `Ψ` of the point and a linear change `L` of the value; this
carries it from a pure to a mixed Shimura variety, where `Ψ` takes a point to a period matrix of
larger genus and `L` selects theta constants. Let `θ` be tame over `Ω₀` in `Ω`, of degree and
format `σ s`. Let `Ψ y = ψ (y, 1 / r y)` for ordinary polynomial maps `ψ`, `r` (`IsPoly ∅`), where
no coordinate of `r` has a zero, and let `σ s` bound their degrees, `dim Y` and `|μ|`. Then
`L ∘ θ ∘ Ψ` is tame over `Ψ⁻¹ Ω₀` in `Ψ⁻¹ Ω`, of degree and format `σ (s + 9)`. -/
theorem IsTameOn.comp [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Fintype κ'] (h : IsTameOn (σ s) (σ s) θ Ω₀ Ω)
    {μ : Type} [Fintype μ] {ψ : Y × (μ → ℝ) → X} {r : Y → μ → ℝ}
    (hψ : IsPoly ∅ (σ s) ψ) (hr : IsPoly ∅ (σ s) r) (ne : ∀ y o, r y o ≠ 0)
    (L : (κ → ℂ) →ₗ[ℂ] κ' → ℂ) (dim : finrank ℝ Y ≤ σ s) (card : Fintype.card μ ≤ σ s)
    {Ψ} (eq : ∀ y, Ψ y = ψ (y, (r y)⁻¹)) :
    IsTameOn (σ (s + 9)) (σ (s + 9)) (L ∘ θ ∘ Ψ) (Ψ ⁻¹' Ω₀) (Ψ ⁻¹' Ω) := by
  -- To a point `(x, u)` of the old lines add unknowns `y` and `e`, with the equations `e * r y = 1`
  -- and `x = ψ (y, e)`. The new lines consist of the points `(y, L u)`.
  let W := (X × (κ → ℂ)) × Y × (μ → ℝ)
  let f : W → _ := fun ((x, _), y, e) ↦ (e * r y - 1, x - ψ (y, e))
  -- The map `φ` takes `((x, u), y, e)` to `(y, L u)`.
  let φ : W →ₗ[ℝ] Y × (κ' → ℂ) :=
    .prod (.fst .. ∘ₗ .snd ..) (L.restrictScalars ℝ ∘ₗ .snd .. ∘ₗ .fst ..)
  have point : IsPoly ∅ 1 fun v : W ↦ v := isPoly_linear .id
  have system : IsPoly ∅ (σ (s + 1)) f := by
    have inverse : IsPoly ∅ (1 + 1 * σ s) fun ((_, y, e) : W) ↦ e * r y - 1 :=
      (point.snd.snd.mul (hr.comp_of_empty point.snd.fst)).sub (IsPolyIn.const 1)
    have base : IsPoly ∅ (σ s) fun (((x, _), t) : W) ↦ x - ψ t :=
      (point.fst.fst.mono (σ.one_le s)).sub ((hψ.comp_of_empty point.snd).mono (one_mul _).le)
    exact (inverse.mono (by small)).prodMk (base.mono (by small))
  have inverse (y e) : e * r y = 1 ↔ e = (r y)⁻¹ := by
    simp [funext_iff, mul_eq_one_iff_eq_inv₀ (ne y _)]
  have image (Ω) : φ '' {z | z.1 ∈ tautologicalLines θ Ω ∧ f z = 0} =
      tautologicalLines (L ∘ θ ∘ Ψ) (Ψ ⁻¹' Ω) := by
    ext ⟨y, w⟩
    simp [tautologicalLines, W, φ, f, eq, sub_eq_zero, inverse, Submodule.mem_span_singleton,
      and_assoc]
  have tame := (IsTameLimit.mono h (by small) le_rfl).image_inter φ system
  rw [image, image] at tame
  exact tame.mono (by small) (by simpa using by small)

/-- **Tameness passes to continuous locally uniform limits of maps.** Let `θ` have no zero on a
closed set `Ω ⊇ Ω₀`. Let `Θ i` be maps, and for each `p ∈ Ω` let there be scalars `a i` such that
`a i • Θ i x` tends to `θ p` as `i` runs along a filter and `x` tends to `p` in `Ω`; this holds if
the `Θ i` converge locally uniformly to a continuous `θ`. Let each point of `Ω₀` lie in `U i`
eventually. Suppose that `Θ i` is tame over `U i` in `Ω`, of degree and format `σ s` for all `i`,
and that `σ s` also bounds `dim X` and the number of coordinates. Then `θ` is tame over `Ω₀` in `Ω`,
of degree and format `σ (s + 5)`. -/
theorem IsTameOn.of_tendsto [FiniteDimensional ℝ X] {ι : Type} {l : Filter ι} [l.NeBot]
    {Θ : ι → X → κ → ℂ} {U : ι → Set X} (closed : IsClosed Ω) (subset : Ω₀ ⊆ Ω)
    (ne : ∀ p ∈ Ω, θ p ≠ 0) (tame : ∀ i, IsTameOn (σ s) (σ s) (Θ i) (U i) Ω)
    (mem : ∀ p ∈ Ω₀, ∀ᶠ i in l, p ∈ U i) (tendsto : ∀ p ∈ Ω, ∃ a : ι → ℂ,
      Tendsto (fun z => a z.1 • Θ z.1 z.2) (l ×ˢ 𝓝[Ω] p) (𝓝 (θ p)))
    (dim : finrank ℝ X ≤ σ s) (card : Fintype.card κ ≤ σ s) :
    IsTameOn (σ (s + 5)) (σ (s + 5)) θ Ω₀ Ω := by
  refine (IsTameLimit.of_tendsto (l := l) tame ?lower ?upper).mono (by small) ?format
  case format => simpa [finrank_pi_fintype] using by small
  case lower =>
    -- The vector `c θ(p)` is the limit of the vectors `c a Θ i p`.
    rintro ⟨p, u⟩ ⟨hp, line⟩
    obtain ⟨c, rfl : c • θ p = u⟩ := Submodule.mem_span_singleton.1 line
    obtain ⟨a, limit⟩ := tendsto p (subset hp)
    have at_p : Tendsto (fun i => a i • Θ i p) l (𝓝 (θ p)) :=
      limit.comp (tendsto_id.prodMk (tendsto_const_nhdsWithin (subset hp)))
    exact ⟨fun i => (p, c • a i • Θ i p), tendsto_const_nhds.prodMk_nhds (at_p.const_smul c),
      (mem p hp).mono fun i hi => ⟨hi, by simp [Submodule.smul_mem]⟩⟩
  case upper =>
    -- Let `(p, u)` be a limit, along a finer filter `near`, of points `(x, w)` on the lines of the
    -- `Θ i`. Then `p` lies in the closed set `Ω`.
    rintro ⟨p, u⟩
    contrapose!
    intro often
    let near := l ×ˢ 𝓝 (p, u) ⊓ 𝓟 {z | z.2 ∈ tautologicalLines (Θ z.1) Ω}
    have : near.NeBot := frequently_iff_neBot.1 often
    have on_line : ∀ᶠ z in near, z.2 ∈ tautologicalLines (Θ z.1) Ω :=
      mem_inf_of_right (mem_principal_self _)
    have inside : ∀ᶠ z in near, z.2.1 ∈ Ω := on_line.mono fun _ => And.left
    have point : Tendsto (fun (_, x, _) => x) near (𝓝 p) := tendsto_inf_left tendsto_snd.fst_nhds
    have hp : p ∈ Ω := closed.mem_of_tendsto point inside
    -- The vectors `w` and `v = a Θ i x` satisfy `v j • w = w j • v`. So do their limits `u` and
    -- `θ p`.
    obtain ⟨a, limit⟩ := tendsto p hp
    have first : Tendsto (fun (i, x, _) => a i • Θ i x) near (𝓝 (θ p)) :=
      limit.comp ((tendsto_inf_left tendsto_fst).prodMk (tendsto_nhdsWithin_iff.2 ⟨point, inside⟩))
    have second : Tendsto (fun (_, _, w) => w) near (𝓝 u) := tendsto_inf_left tendsto_snd.snd_nhds
    have proportional (j) : θ p j • u = u j • θ p := by
      refine tendsto_nhds_unique_of_eventuallyEq ((first.apply_nhds j).smul second)
        ((second.apply_nhds j).smul first) (on_line.mono fun (i, x, w) ⟨_, line⟩ => ?_)
      obtain ⟨c, rfl : c • Θ i x = w⟩ := Submodule.mem_span_singleton.1 line
      simp [smul_smul, mul_comm, mul_left_comm]
    obtain ⟨j, ne_j⟩ := Function.ne_iff.1 (ne p hp)
    exact ⟨hp, (Submodule.smul_mem_iff _ ne_j).1 (by simp [proportional, Submodule.smul_mem])⟩

end Khovanskii

/-! ### Subvarieties -/

namespace QuasiProjectiveModel

variable {A : Type} {P : QuasiProjectiveModel A} {b s : ℕ} {V 𝔉 : Set A} {σ : GrowthScale}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- **Subvarieties of a projective model are tame limits.** Let the coordinate map `θ` of the model
`P` be tame over a set `𝔉`, of degree `σ s` and format `b`, and let `V` be cut out by equations of
degree at most `σ s` in `θ`, with any complex coefficients (`IsCutOut univ`). Then `V ∩ 𝔉` is a tame
limit in `V` of degree `σ (s + 4)` and format `b + 3`; so the format does not depend on the degree
of `V`. -/
theorem IsCutOut.isTameLimit (hV : P.IsCutOut univ (σ s) V)
    (lines : IsTameOn (σ s) b P.coords 𝔉 P.carrier) :
    IsTameLimit (σ (s + 4)) (b + 3) (V ∩ 𝔉) V := by
  -- A point lies in `V` if the equations `𝓔` vanish at a vector `u ≠ 0` on its line. First cut the
  -- lines with these equations.
  let 𝓔 := P.equations univ (σ s) V
  let zeros (S : Set A) := {z ∈ tautologicalLines P.coords S | ∀ F ∈ 𝓔, F.eval z.2 = 0}
  have cut : IsTameLimit (σ (s + 2)) (b + 1) (zeros 𝔉) (zeros P.carrier) := by
    simpa only [MvPolynomial.zeroLocus_span] using!
      lines.inter_zeroLocus (.snd ..) (𝓔 := 𝓔) fun _ hF => hF.2.1
  -- The condition `u ≠ 0` is the equation `q u * r = 1` in a further unknown `r`.
  obtain ⟨q, poly, -, zero_iff⟩ :=
    (isPoly_linear (𝒢 := ∅) (E := P.κ → ℂ) .id).exists_nonneg_eq_zero_iff
  let W := (A × (P.κ → ℂ)) × ℝ
  have point : IsPoly ∅ 1 fun z : W ↦ z := isPoly_linear .id
  have unit : IsPoly ∅ 3 fun (((_, u), r) : W) ↦ q u * r - 1 :=
    ((poly.comp_of_empty point.fst.snd).mul point.snd).sub (IsPolyIn.const 1)
  have ne_iff (u) : (∃ r, q u * r - 1 = 0) ↔ u ≠ 0 := by
    simp [sub_eq_zero, ← isUnit_iff_exists_inv, zero_iff]
  -- Project to `A`. The image over `𝔉` is a tame limit in the whole image. The first contains
  -- `V ∩ 𝔉`, and the second lies in `V`.
  let image (S : Set A) := {x | ∃ u, (x, u) ∈ zeros S ∧ u ≠ 0}
  have tame : IsTameLimit (σ (s + 4)) (b + 3) (image 𝔉) (image P.carrier) := by
    simpa [W, Set.image, ne_iff] using! cut.image_inter (.fst .. ∘ₗ .fst ..) (unit.mono (by small))
  have contains : V ∩ 𝔉 ⊆ image 𝔉 := fun x ⟨in_V, in_𝔉⟩ =>
    ⟨P.coords x, ⟨⟨in_𝔉, Submodule.mem_span_singleton_self _⟩,
      fun F hF => eval_eq_zero_of_mem_ideal hF.1 in_V⟩, P.ne_zero _ (hV.isClosed.subset in_V)⟩
  have subset : image P.carrier ⊆ V := fun x ⟨u, ⟨⟨hx, line⟩, zero⟩, ne⟩ =>
    hV.mem_of_forall_eval_eq_zero hx (.of_mem_span line ne) zero
  exact tame.of_subset contains subset

end QuasiProjectiveModel
