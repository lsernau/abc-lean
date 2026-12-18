import Lib.MixedDomain.Monodromy.NormalFunction

/-!
# The theorem of the fixed part for mixed period maps

This file shows that families of points in a mixed domain vary only in the directions of their
monodromy. Let `f` and `f'` be mixed period maps: holomorphic maps from one connected cover of an
algebraic variety to the domain of a mixed datum with Lie algebra `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, equivariant
under a subgroup `G` of finite index in the deck group, with integral monodromy and moderate growth
in the fibre directions. Let `μ`, `μ'` be their Hodge cocharacters and `ρ`, `ρ'` their monodromies.
For each endomorphism `b` of `P_ℂ` the operator `ad μ' b - b ad μ` is constant modulo the span of
the `ρ'(γ) b ρ(γ)⁻¹` (`adMatrix_mul_sub_mul_mem_span`).

The monodromy on `P_ℝ` with the translations to the values `(y, v, s)` of `f` is a gauge system
(`gaugeSystem`). The theorem for gauge systems puts `dy`, `dv` and `d Im s`, read through the gauge,
into the span, and `dμ` is a combination of these (`adMatrix_fderiv_μ`). Ax–Schanuel uses the case
`f = f'` and the case `b = 1` with `f` constant (`adMatrix_μ_sub_mem_adjoin`), and
`New.Mixed.Dichotomy.DegenerationDescends` the case `b = 1`.

Reference: André, *Mumford–Tate groups of mixed Hodge structures and the theorem of the fixed part*,
Compositio Math. 82, 1992, §5, Theorem 1; Gao, 2017 (arXiv 1310.1302), Theorems 3.6, 8.1;
Steenbrink–Zucker 1985.
-/

open Matrix Set Complex Submodule PolarizedMixedDatum

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

noncomputable section

namespace UniversalCover.MixedPeriodMap

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {σ : Type} [Fintype σ]
  {p : UniversalCover σ} {G : Subgroup (deck p)} (f f' : p.MixedPeriodMap G M)
  {J : Type} (F : J → p.MixedPeriodMap G M) (j : J)

/-! ### The gauge system on `P` -/

/-- The variation of mixed Hodge structure that the member `f = F j` of a family of period maps
defines on the real Lie algebra `P_ℝ = ℝ w ⊕ 𝔢 ⊕ V ⊕ W` of the datum, with the associated graded
variation `graded`. The monodromy `π γ` is the integer matrix of the adjoint action of `f.ρ γ`, read
over `ℝ`. The gauge `U x` is the translation that moves `f x = (y, v, s)` to `(y, 0, i Im s)`
(`Point.gauge`), and `dU = θ(A) U`. Here `A` is the tuple of the one-forms
`w ↦ (dv w, Im ds (i w))` (`connection`) of all members, and `θ a` is minus the bracket with the
component of `a j` in
`V ⊕ W`. The weights are the degrees for `ad w`: `0` on `ℝ w ⊕ 𝔢`, `1` on `V` and `2` on `W`, so
`θ a` raises them. As the members share `A`, the linear maps between two of them form a gauge
system. -/
def gaugeSystem : GaugeSystem (fun γ a j => (F j).graded.ρ γ *ᵥ a j)
    (fun x b c j => (F j).connection x b c) M.Index where
  gr := (F j).graded
  π := (Int.castRingHom ℝ).mapMatrix.toMonoidHom.comp ((M.adjointRep ℤ).comp (F j).ρ)
  θ := -(M.adMatrix ℝ).toLinearMap ∘ₗ IsLinearMap.mk'
    (fun a : J → M.LieAlg ℝ => .mk (t := 0) (x := 0) (v := (a j).v) (s := (a j).s))
    (by constructor <;> intros <;> ext <;> simp)
  degree := LieAlg.mk (t := 0) (x := 0) (v := 1) (s := 2)
  U x := (F j x).gauge
  integral _ _ _ := ⟨_, rfl⟩
  ρ_mul_θ γ a := by
    -- The linear part of an automorphism preserves brackets.
    let g := ((F j).ρ γ).linearMatrix ℝ
    change g * -M.adMatrix ℝ _ = -M.adMatrix ℝ _ * g
    rw [mul_neg, neg_mul, mul_adMatrix (Aut.linearMatrix_mulVec_lie _)]
    simp [g, Aut.linearMatrix_mulVec, graded]
  degree_eq γ := by
    rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [graded, Aut.linearMatrix, LieAlg.mk]
  θ_eq_zero a := by
    rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [adMatrix, LieAlg.mk, Bracket.bracket, LieAlg.t,
      LieAlg.x, LieAlg.v, LinearMap.funLeft, Function.comp_def, ← Pi.zero_def]
  isUnit x := (F j x).isUnit_gauge
  analyticAt x := (fderiv_gauge ((F j).analyticAt x)).1
  U_smul γ x := (F j).map_smul γ x ▸ (F j x).gauge_smul_mul ((F j).ρ γ)
  fderiv_U x w := by
    refine ((fderiv_gauge ((F j).analyticAt x)).2 w).trans ?_
    simp [connection, RiemannDomain.fderiv, Point.maurerCartan,
      (((F j).isHolomorphicMap x).cauchyRiemann_fibre (p.mem_sheet_source x) w).2]

open scoped Matrix.Norms.Operator in
/-- Infinitesimal variations are inner. Write `F j = (y, v, s)`, with `y` in the hermitian domain,
`v` along the abelian fibre and `s` along the torus, and let `U` be the gauge at `x`. On the graded
Lie algebra `K` is the bracket with `2 y`, and the form `A = (dv b, Im ds c)` acts by minus the
bracket. So the variation in the directions `a`, `b`, `c` is the bracket with the vector `e` such
that `U e = 2 dy a - A`. -/
theorem variation_eq_adMatrix {x a b c} {e : M.LieAlg ℝ} (he : (F j x).gauge *ᵥ e =
      LieAlg.mk 0 ((2 : ℝ) • (p.fderiv ℝ (F j) x a).y) 0 0 - (F j).connection x b c) :
    (gaugeSystem F j).variation x a b c = M.adMatrix ℝ e := by
  -- By definition twice the Weil operator, `K`, is the bracket with `2 y`, linear in the point.
  let L := (M.adMatrix ℝ).toLinearMap ∘ₗ IsLinearMap.mk'
      (fun q : M.Point => .mk 0 ((2 : ℝ) • q.y) 0 0)
    (by constructor <;> intros <;> ext <;> simp [mul_left_comm])
  have K_eq : (gaugeSystem F j).gr.K = L ∘ F j := rfl
  have dK : p.fderiv ℝ (gaugeSystem F j).gr.K x a = L (p.fderiv ℝ (F j) x a) :=
    K_eq ▸ L.fderiv_comp_apply ((F j).analyticAt x) a
  -- Also `θ = -ad`, and the gauge is an automorphism of `P_ℝ`.
  have conj : (F j x).gauge * M.adMatrix ℝ e =
      (-M.adMatrix ℝ ((F j).connection x b c) + L (p.fderiv ℝ (F j) x a)) * (F j x).gauge := by
    rw [mul_adMatrix (by simp [Point.gauge]), he, map_sub, sub_eq_neg_add]
    rfl
  rw [GaugeSystem.variation, dK, mul_assoc, inv_mul_eq_iff_eq_mul_of_invertible]
  exact conj.symm

open scoped Matrix.Norms.Operator in
/-- Let `μ` be the Hodge cocharacter along `F j`, let `w` be a tangent vector at `x`, and let
`z a b c` be the infinitesimal variation of the gauge system at `x` in the directions `a`, `b`, `c`
(`GaugeSystem.variation`), read over `ℂ`. Then the bracket with the derivative `dμ w` is
`z 0 (-w / 2) (-i w) - i z (w / 2) (-i w / 2) w`. The directions do not depend on `j`, and the
theorem of the fixed part applies to these variations. -/
theorem adMatrix_fderiv_μ (x w) :
    let z (a b c) := ((gaugeSystem F j).variation x a b c).map ofReal
    let h := (1 / 2 : ℝ) • w
    M.adMatrix ℂ (p.fderiv ℝ (Point.μ ∘ F j) x w) = z 0 (-h) (-I • w) - I • z h (-I • h) w := by
  -- The two variations are the brackets with `Re e` and `-Im e` for `e = dμ w`. Indeed we know
  -- `U e` (`map_gauge_mulVec_fderiv_μ`), and the real matrix `U` commutes with `Re` and `Im`.
  intro z h
  let e := p.fderiv ℝ (Point.μ ∘ F j) x w
  let d := p.fderiv ℝ (F j) x
  have formula : (F j x).gauge.map ofReal *ᵥ e = LieAlg.mk 0 (-I • ofReal ∘ (d w).y)
      ((1 / 2 : ℂ) • (ofReal ∘ (d w).v - I • ofReal ∘ (d (I • w)).v))
      (ofReal ∘ im ∘ (d (I • w)).s + I • ofReal ∘ im ∘ (d w).s) := by
    simpa only [Function.comp_apply, p.sheet_apply_self] using!
      ((F j).isHolomorphicMap x).map_gauge_mulVec_fderiv_μ (p.mem_sheet_source x) w
  have real_part : (gaugeSystem F j).variation x 0 (-h) (-I • w) = M.adMatrix ℝ (re ∘ e) := by
    apply variation_eq_adMatrix
    rw [← re_comp_map_ofReal_mulVec, formula]
    ext <;> simp [d, h, connection]
  have imaginary_part :
      (gaugeSystem F j).variation x h (-I • h) w = M.adMatrix ℝ (-im ∘ e) := by
    apply variation_eq_adMatrix
    rw [mulVec_neg, ← im_comp_map_ofReal_mulVec, formula]
    ext <;> simp [d, h, connection, smul_comm I]
  have split : e = ofReal ∘ re ∘ e - I • ofReal ∘ (-im ∘ e) :=
    funext fun _ => by simp [mul_comm I]
  have complex (a) : (M.adMatrix ℝ a).map ofReal = M.adMatrix ℂ (ofReal ∘ a) :=
    map_adMatrix a ofRealHom
  simp only [z, real_part, imaginary_part, complex, ← _root_.map_smul, ← map_sub, ← split, e]

/-! ### The theorem of the fixed part -/

variable [G.FiniteIndex]

open scoped Matrix.Norms.Operator in
/-- **Theorem of the fixed part**, in a form for pairs of period maps. Let `f` and `f'` be mixed
period maps on one connected cover,
equivariant under a subgroup `G` of finite index in the deck group, with Hodge cocharacters `μ`,
`μ'` and monodromies `ρ`, `ρ'`, and let `b` be an endomorphism of `P_ℂ`. Then `ad μ' b - b ad μ` is
constant modulo the span of the `ρ'(γ) b ρ(γ)⁻¹`. -/
theorem adMatrix_mul_sub_mul_mem_span (b : Matrix M.Index M.Index ℂ) (x o : p.Y) :
    M.adMatrix ℂ ((f' x).μ - (f' o).μ) * b - b * M.adMatrix ℂ ((f x).μ - (f o).μ) ∈
      span ℂ (range fun γ => M.adjointRep ℂ (f'.ρ γ) * b * M.adjointRep ℂ (f.ρ γ⁻¹)) := by
  let S := span ℂ (range fun γ => M.adjointRep ℂ (f'.ρ γ) * b * M.adjointRep ℂ (f.ρ γ⁻¹))
  -- Let `T` list the gauge systems of `f` and `f'`. The theorem for the system of linear maps
  -- between them, evaluated at `b`, puts variations into `S`.
  let F := ![f, f']
  let T := gaugeSystem F
  have complex (j γ) : ((T j).π γ).map ofReal = M.adjointRep ℂ ((F j).ρ γ) :=
    map_adjointRep _
  have variation_mem (x u v w) : ((T 1).variation x u v w).map ofReal * b -
      b * ((T 0).variation x u v w).map ofReal ∈ S := by
    have mem := ((T 0).hom (T 1)).variation_mem_span (isRigidForm F) x u v w
    rw [GaugeSystem.variation_hom] at mem
    simpa [complex, -map_inv] using! mul_sub_mul_mem_span mem b
  -- It suffices that the derivatives of the pair `(μ, μ')` lie in the space `W` of those pairs
  -- `(a, a')` with `ad a' b - b ad a ∈ S`.
  let W := S.comap ((-.mulLeft ℂ b ∘ₗ (M.adMatrix ℂ).toLinearMap).coprod
    (.mulRight ℂ b ∘ₗ (M.adMatrix ℂ).toLinearMap))
  have mem_W (a a') : (a, a') ∈ W ↔ M.adMatrix ℂ a' * b - b * M.adMatrix ℂ a ∈ S := by
    simp [W, neg_add_eq_sub]
  have hμ (f : p.MixedPeriodMap G M) : p.Analytic ℝ (Point.μ ∘ f) :=
    fun x => (Point.analyticAt_μ _).comp (f.analyticAt x)
  rw [← mem_W]
  refine (forall_sub_mem_iff_fderiv_mem (φ := fun x => ((f x).μ, (f' x).μ))
    (fun x => (hμ f x).prod (hμ f' x)) (W.restrictScalars ℝ)).2 (fun x w => ?_) x o
  have pair : p.fderiv ℝ (fun x => ((f x).μ, (f' x).μ)) x w =
      (p.fderiv ℝ (Point.μ ∘ F 0) x w, p.fderiv ℝ (Point.μ ∘ F 1) x w) :=
    p.fderiv_prodMk (hμ f x) (hμ f' x) w
  -- Both `ad dμ` and `ad dμ'` are the same complex combination of variations.
  rw [restrictScalars_mem, pair, mem_W, adMatrix_fderiv_μ, adMatrix_fderiv_μ]
  -- The expression `z' b - b z` is linear in the pair `(z, z')`.
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, sub_sub_sub_comm, ← smul_sub]
  exact S.sub_mem (variation_mem x _ _ _) (S.smul_mem I (variation_mem x _ _ _))

/-- If `G` has finite index in the deck group, the difference of the Hodge cocharacters of two
values of `f` acts on `P_ℂ` by an element of the algebra of the monodromy operators. -/
theorem adMatrix_μ_sub_mem_adjoin (x o : p.Y) : M.adMatrix ℂ ((f x).μ - (f o).μ) ∈
    Algebra.adjoin ℂ (range fun γ => M.adjointRep ℂ (f.ρ γ)) := by
  -- Compare `f` with a constant period map, which has trivial monodromy, and take `b = 1`.
  let c : p.MixedPeriodMap G M :=
    { toFun _ := f o
      ρ := 1
      isHolomorphicMap _ := ChartedSet.isHolomorphicMap_const (f.mem_domain o)
      map_smul := by simp
      hasPluriharmonicMajorant := ⟨fun _ => f.hasPluriharmonicMajorant.one_le o, fun _ => 1,
        p.holomorphic_const 1, by simp, isPolyBounded_const _⟩ }
  exact Algebra.span_le_adjoin ℂ _ (by simpa [c] using c.adMatrix_mul_sub_mul_mem_span f 1 x o)

end UniversalCover.MixedPeriodMap
