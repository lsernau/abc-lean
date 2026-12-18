import Lib.Automorphic.FormRing.Cone
import Lib.Hermitian.Slice.Irreducible
import Lib.LinearAlgebra.Determinant.Bounds
import Lib.Valuation.Polynomial.Symmetric

/-!
# The Baily–Borel embedding

This file embeds an arithmetic quotient `Γ \ X` in projective space by automorphic forms. Here `X`
is a hermitian symmetric domain, and `Γ` is an arithmetic group congruent to `1` modulo `3`. A
*model* (`Model`) is a projective embedding of `Γ \ X` with locally closed image. Only cusp forms
are used, and the boundary of the Baily–Borel compactification is not described. A *cusp form* is
here a form of bounded Petersson norm (`boundedForms`); in weight `0` this includes the constants.

Cusp forms `θ` *generate locally* if near each point every cusp form of a multiple of their weight
is a quotient of polynomials in them. Such forms are a model (`GeneratesFormsLocally.toModel`): they
separate orbits, immerse `X` and are proper off hypersurfaces, because cusp forms of large weight do
so and are rational in `θ` near each point. A basis of large weight generates locally, with powers
of boundary forms as denominators (`GeneratesForms`), so every `Γ` has a model (`exists_model`).
`FormRing.Generation`, `Lib.Automorphic.Tower` and `New.Shimura` build on this.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10, as stated in Milne, Shimura varieties and moduli, 2011, Thm 4.2, and Introduction to
Shimura varieties, Thm 3.12.
-/

open Matrix MvPolynomial Set Filter Topology

noncomputable section

namespace HermitianDatum

variable {n k : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut}
  {κ : Type} {θ : (Fin n → ℝ) → κ → ℂ} {y : Fin n → ℝ}

/-- For an arithmetic group of level three the cusp forms of each large weight generate. -/
theorem exists_generatesForms [Γ.FiniteIndex] (le : Γ ≤ D.congruenceSubgroup 3) :
    ∃ k₀, ∀ k ≥ k₀, ∃ (r : ℕ) (θ : (Fin n → ℝ) → Fin r → ℂ),
      D.GeneratesForms Γ k θ := by
  obtain ⟨τ, s, disc⟩ := D.exists_discrLE
  refine ⟨τ (s + 300), fun k large => ?_⟩
  obtain ⟨r, θ, basis⟩ := exists_isFormBasis Γ k
  exact ⟨r, θ, basis.toSpansCuspForms, .of_discrLE disc large, inferInstance, le⟩

/-! ### Forms that generate locally -/

variable (D) in
/-- The cusp forms `θ_i` of weight `k` for the arithmetic group `Γ` generate locally: near each
point every cusp form of weight `k j` is a rational function of them. This is enough for `θ`
to embed `Γ \ X` in projective space. -/
structure GeneratesFormsLocally (Γ : Subgroup D.aut) (k : ℕ) {κ : Type}
    (θ : (Fin n → ℝ) → κ → ℂ) : Prop where
  /-- `Γ` is arithmetic. -/
  finiteIndex : Γ.FiniteIndex
  /-- The elements of `Γ` are congruent to `1` modulo `3`. -/
  le_congruenceSubgroup : Γ ≤ D.congruenceSubgroup 3
  /-- The weight is positive. -/
  pos : 0 < k
  /-- Each `θ_i` is a cusp form of weight `k`. -/
  mem_boundedForms : ∀ i, (θ · i) ∈ D.boundedForms Γ k
  /-- For each point `y`, a form of weight `k j` with bounded Petersson norm is `F(θ) / G(θ)`,
  where `F` and `G` are homogeneous, their degrees differ by `j`, and `G(θ y) ≠ 0`. -/
  exists_mul_eval_eq : ∀ j, ∀ f ∈ D.boundedForms Γ (k * j), ∀ y ∈ D.domain,
    ∃ (e : ℕ) (F G : MvPolynomial κ ℂ), F.IsHomogeneous (e + j) ∧ G.IsHomogeneous e ∧
      eval (θ y) G ≠ 0 ∧ ∀ x ∈ D.domain, f x * eval (θ x) G = eval (θ x) F

/-- Let `θ` span the cusp forms of weight `k ≥ 8 (n² + 1)` for an arithmetic group of level three,
and let the boundary forms, whose powers serve as denominators (`IsBoundaryForm`), have no common
zero. Then `θ` generates locally. -/
theorem GeneratesForms.generatesFormsLocally [Fintype κ] (hθ : D.GeneratesForms Γ k θ) :
    D.GeneratesFormsLocally Γ k θ where
  __ := hθ
  pos := hθ.pos
  exists_mul_eval_eq j f hf y hy := by
    -- Divide a polynomial by a power of a boundary form `β = L(θ)` with `β(y) ≠ 0`.
    obtain ⟨β, boundary, ne⟩ := hθ.exists_isBoundaryForm y hy
    obtain ⟨L, hL, β_eq⟩ :=
      hθ.exists_eval_eq (boundedForms_anti hθ.le_congruenceSubgroup boundary.mem)
    obtain ⟨F, hF, eq⟩ :=
      hθ.exists_pow_mul_eq_eval boundary j f (boundedForms_le_automorphicForms hf)
    refine ⟨j + 1, F, L ^ (j + 1), by convert hF using 1; ring, by simpa using hL.pow (j + 1),
      by simp [← β_eq y hy, ne], fun x hx => ?_⟩
    rw [map_pow, ← β_eq x hx, ← eq x hx, mul_comm]

/-- Generators are semiproper off a coordinate that is a boundary form. -/
theorem GeneratesForms.isSemiproperAt [Fintype κ] (hθ : D.GeneratesForms Γ k θ) {b}
    (boundary : D.IsBoundaryForm k (θ · b)) {x : κ → ℂ} (ne : x b ≠ 0) :
    IsSemiproperAt θ D.domain x :=
  have := hθ.finiteIndex
  isSemiproperAt_of_isBigO hθ.mem_boundedForms hθ.pos (hθ.isBigO_sq boundary) ne

namespace GeneratesFormsLocally

variable (hθ : D.GeneratesFormsLocally Γ k θ)
include hθ

theorem mem_automorphicForms (i) :
    (θ · i) ∈ D.automorphicForms Γ k := boundedForms_le_automorphicForms (hθ.mem_boundedForms i)

/-- **Cusp forms are rational in `θ` near each point.** Let `z` be cusp forms of weight `k j > 0`.
Given `y`, there are polynomials `H_l` without constant term that send the nonzero multiples of
`θ(y)` to nonzero multiples of `z(y)`, and the line of each `θ(x)` into the line of `z(x)`. -/
theorem exists_eval_mapsTo_span {j r} {z : _ → Fin r → ℂ} (pos : 0 < j)
    (hz : ∀ l, (z · l) ∈ D.boundedForms Γ (k * j)) (hy : y ∈ D.domain) : ∃ H : Fin r → _,
      eval 0 ∘ H = 0 ∧ (∀ v, Proportional (θ y) v → Proportional (z y) (eval v ∘ H)) ∧
        ∀ x ∈ D.domain, MapsTo (eval · ∘ H) (ℂ ∙ θ x) (ℂ ∙ z x) := by
  -- Write `z_l = F_l / G_l` near `y`, and clear the denominators.
  choose d F G hF hG G_ne eq using fun l => hθ.exists_mul_eval_eq _ _ (hz l) y hy
  let H (l) := F l * ∏ l' ∈ Finset.univ.erase l, G l'
  have value (x) (hx : x ∈ D.domain) (c : ℂ) :
      eval (c • θ x) ∘ H = (eval (c • θ x) (∏ l, G l) * c ^ j) • z x := by
    ext l
    simp only [H, Function.comp_apply, Pi.smul_apply, map_mul, (hF l).eval_smul, (hG l).eval_smul,
      ← Finset.mul_prod_erase _ G (Finset.mem_univ l), ← eq l x hx]
    ring
  refine ⟨H, by simpa [pos.ne'] using value y hy 0, ?_, fun x hx v hv => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨_, by simp [(hG _).eval_smul, Finset.prod_eq_zero_iff, hc, G_ne], value y hy c⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    exact Submodule.mem_span_singleton.2 ⟨_, (value x hx c).symm⟩

/-- Forms that generate locally separate orbits: if `θ(x)` is a multiple of `θ(y)`, for points `x`
and `y` of the domain, then `x = γ y` for some `γ ∈ Γ`. -/
theorem exists_act_eq {x} (hx : x ∈ D.domain) (hy : y ∈ D.domain) (a : ℂ) (eq : θ x = a • θ y) :
    ∃ γ ∈ Γ, x = γ • y := by
  -- Otherwise some cusp form `g` of large weight vanishes at `y`, but not at `x`. Write `g = F / G`
  -- near `x`. Then `F` vanishes at `θ y`, so at `θ x`.
  by_contra! other
  obtain ⟨τ, s, disc⟩ := D.exists_discrLE
  obtain ⟨g, hg, g_ne, zero⟩ := exists_mem_boundedForms_ne_zero disc hθ.le_congruenceSubgroup
    (Nat.le_mul_of_pos_left _ hθ.pos) hx hy
  obtain ⟨e, F, G, hF, -, G_ne, quotient⟩ := hθ.exists_mul_eval_eq _ g hg x hx
  have F_zero : eval (θ x) F = 0 := by simp [eq, hF.eval_smul, ← quotient y hy, zero other]
  exact mul_ne_zero g_ne G_ne ((quotient x hx).trans F_zero)

/-- In any chart, forms that generate locally are an immersion into projective space at every point
of the domain. -/
theorem isProjectiveImmersionAt [Fintype κ] (c : D.Chart) (y) (hy : y ∈ D.domain) :
    IsProjectiveImmersionAt (θ ∘ c.point) (c.coord y) := by
  -- Some cusp forms `z` of large weight have a nonzero Wronskian, so they are an immersion; it
  -- factors through `θ`.
  obtain ⟨τ, s, disc⟩ := D.exists_discrLE
  obtain ⟨g, hg, W_ne⟩ := c.exists_wronskian_ne_zero disc hθ.le_congruenceSubgroup
    (Nat.le_mul_of_pos_left _ hθ.pos) hy
  let z (x i) := g i x
  have immersion : IsProjectiveImmersionAt (z ∘ c.point) (c.coord y) :=
    (c.isProjectiveImmersionAt_iff (hg · |>.1) hy).2 ⟨id, W_ne⟩
  -- Polynomials `H` without constant term send `θ(y)` to a nonzero multiple of `z(y)`.
  obtain ⟨H, origin, regular, line⟩ :=
    hθ.exists_eval_mapsTo_span (z := z) (τ.one_le _) hg (c.point_mem (c.coord_mem hy))
  have hH : Differentiable ℂ (eval · ∘ H) := differentiable_pi.2 fun l v =>
    (AnalyticOnNhd.eval_mvPolynomial (H l) v trivial).differentiableAt
  have H_ne : eval ((θ ∘ c.point) (c.coord y)) ∘ H ≠ 0 :=
    (regular _ .rfl).ne_zero immersion.ne_zero
  -- The map `H` sends the line of `θ` to that of `z`.
  have analytic : AnalyticAt ℂ (θ ∘ c.point) (c.coord y) :=
    c.isHolomorphicMap_point.analyticOnNhd_pi (hθ.mem_boundedForms · |>.1) _ (c.coord_mem hy)
  exact immersion.of_mapsTo_span analytic origin
    ((c.tendsto_point hy).eventually (eventually_nhdsWithin_of_forall line)) (hH _) H_ne

/-- **The image is locally closed.** Each point of the cone over the image lies off a hypersurface,
off which the cone comes locally from a compact part of the domain (`IsSemiproperAt`). -/
theorem exists_isSemiproperAt_off_hypersurface (x : κ → ℂ) (hx : x ∈ coneOver θ D.domain) :
    ∃ F, eval x F ≠ 0 ∧ ∀ v, eval v F ≠ 0 → IsSemiproperAt θ D.domain v := by
  -- Let `x` lie over `y`. Take generators `z = (β, η)` that begin with a boundary form `β` with
  -- `β(y) ≠ 0`, and the hypersurface of `H_0`.
  obtain ⟨y, hy, above⟩ := hx
  have := hθ.finiteIndex
  obtain ⟨j, generators⟩ := exists_generatesForms hθ.le_congruenceSubgroup
  obtain ⟨r, η, hη⟩ := generators (k * j) (Nat.le_mul_of_pos_left j hθ.pos)
  obtain ⟨β, boundary, β_ne⟩ := hη.exists_isBoundaryForm y hy
  let z (p) := vecCons (β p) (η p)
  have spans : D.SpansCuspForms Γ (k * j) z := .of_comp .succ hη.toSpansCuspForms
    (Fin.cases (boundedForms_anti hη.le_congruenceSubgroup boundary.mem) hη.mem_boundedForms)
  have hz : D.GeneratesForms Γ (k * j) z := { spans, hη with }
  obtain ⟨H, origin, regular, line⟩ :=
    hθ.exists_eval_mapsTo_span (Nat.pos_of_mul_pos_left hz.pos) hz.mem_boundedForms hy
  refine ⟨H 0, ?_, fun v off => ?_⟩
  · obtain ⟨t, ht, eq⟩ := regular x above
    exact (congrFun eq 0).trans_ne (mul_ne_zero ht β_ne)
  -- Off this hypersurface `z` is semiproper at `H(v)`. The same compact set `K` serves for `θ`.
  have proper : IsSemiproperAt z D.domain (eval v ∘ H) :=
    hz.isSemiproperAt (b := 0) boundary off
  have v_ne : v ≠ 0 := fun zero => proper.point_ne_zero (zero ▸ origin)
  obtain ⟨K, subset, compact, near⟩ := proper.exists_isCompact
  refine ⟨v_ne, K, subset, compact, ?_⟩
  -- If `w` is near `v` and a multiple of `θ q`, then `H(w)` is one of `z q`. So `z q` lies over
  -- some `p ∈ K`, and `q` is a translate of `p`.
  filter_upwards [(continuous_pi fun l => (H l).continuous_eval).continuousAt.eventually near]
    with w in_K q hq mem
  obtain ⟨p, hp, c, -, eq : z q = c • z p⟩ := in_K q hq (line q hq mem)
  obtain ⟨γ, hγ, rfl⟩ := hz.generatesFormsLocally.exists_act_eq hq (subset hp) c eq
  exact ⟨p, hp, proportional_act hθ.mem_automorphicForms hγ (subset hp)⟩

/-- **Forms that generate locally are a model**: they are the homogeneous coordinates of a
projective embedding of `Γ \ X` with locally closed image. -/
@[reducible] def toModel [Fintype κ] : D.Model where
  κ := κ
  θ := θ
  Γ := Γ
  le_congruenceSubgroup := hθ.le_congruenceSubgroup
  finiteIndex := hθ.finiteIndex
  exists_mem_growthLE :=
    have := hθ.finiteIndex
    ⟨_, fun i => automorphicForms_le_growthLE k (hθ.mem_automorphicForms i)⟩
  proportional_iff y hy y' hy' := ⟨fun ⟨a, _, eq⟩ => hθ.exists_act_eq hy' hy a eq, by
    rintro ⟨γ, hγ, rfl⟩
    exact HermitianDatum.proportional_act hθ.mem_automorphicForms hγ hy⟩
  isLocalEmbedding :=
    let c := D.fixedChart
    .of_comp (hθ.mem_boundedForms · |>.1) c.isHolomorphic_coord
      (fun _ hy => (c.isHolomorphicMap_point.analyticOnNhd _ (c.coord_mem hy)).differentiableAt)
      (fun _ => c.point_coord) (hθ.isProjectiveImmersionAt c)
  exists_isSemiproperAt_off_hypersurface := hθ.exists_isSemiproperAt_off_hypersurface

end GeneratesFormsLocally

/-! ### Generators -/

variable [Fintype κ]

/-- Generators have no common zero on the domain. -/
theorem GeneratesForms.ne_zero (hθ : D.GeneratesForms Γ k θ) (hy : y ∈ D.domain) : θ y ≠ 0 :=
  hθ.generatesFormsLocally.toModel.isLocalEmbedding.ne_zero y hy

/-- At each point some generators have a nonzero Wronskian. -/
theorem GeneratesForms.exists_wronskian_ne_zero (hθ : D.GeneratesForms Γ k θ) (c : D.Chart) (y)
    (hy : y ∈ D.domain) : ∃ J : Fin (D.dim + 1) → κ, c.wronskian (fun i x => θ x (J i)) y ≠ 0 :=
  hθ.generatesFormsLocally.toModel.exists_wronskian_ne_zero c hy

/-- **The Baily–Borel embedding.** An arithmetic group `Γ` congruent to `1` modulo `3` has a model:
holomorphic functions of polynomial growth embed `Γ \ X` in projective space, with locally closed
image. In the proof they are cusp forms of one weight. -/
theorem exists_model [Γ.FiniteIndex] (le : Γ ≤ D.congruenceSubgroup 3) :
    ∃ P : D.Model, P.Γ = Γ :=
  have ⟨_, generators⟩ := exists_generatesForms le
  have ⟨_, _, hθ⟩ := generators _ le_rfl
  ⟨hθ.generatesFormsLocally.toModel, rfl⟩

/-- In an automorphic model of weight `k` the first coordinates of the charts cut out the
boundary. -/
theorem Model.IsAutomorphic.isBoundary {P : D.Model} (hP : P.IsAutomorphic k) :
    IsBoundary P.θ D.domain (range fun J : P.Atlas k => {J 0}) where
  isOffZeroLocus y hy :=
    (hP.exists_wronskianChart y hy).elim fun J ne => ⟨{J 0}, by simp, by simpa⟩
  isSemiproperAt := by
    rintro x ⟨_, ⟨J, rfl⟩, ne⟩
    exact hP.isSemiproperAt J.isBoundaryForm (by simpa using ne)

/-- In an automorphic model of weight `k`, a point `v` of the Zariski closure of the cone lies in
the cone itself if it lies in a chart: the coordinate `X_(J 0)` vanishes on the boundary and not at
`v`, so near `v` the cone lies over a compact part of the domain (`IsSemiproperAt`), and therefore
it is closed there. Moreover, the cone is dense in its Zariski closure for the usual topology. -/
theorem Model.IsAutomorphic.mem_cone {P : D.Model} (hP : P.IsAutomorphic k) (J : P.Atlas k) {v}
    (ne : v (J 0) ≠ 0) (closure : v ∈ zeroLocus ℂ (vanishingIdeal ℂ P.cone)) :
    v ∈ P.cone :=
  P.mem_coneOver_of_mem_zeroLocus closure (hP.isSemiproperAt J.isBoundaryForm ne)

end HermitianDatum
