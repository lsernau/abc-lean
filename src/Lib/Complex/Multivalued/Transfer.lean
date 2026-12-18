import Lib.Complex.Variety.FiniteEtale
import Lib.Complex.Multivalued.Basic
import Lib.Complex.RiemannDomain.Ring

/-!
# Functions on a cover that an algebraic cover dominates

This file contains the last step of Riemann's existence theorem. Let `p : Y → ℂ^σ ∖ {Δ = 0}` be the
universal covering. A holomorphic function on `Y` has *moderate growth*, or is *moderate*, if it
grows at most polynomially in `‖p‖` and `1 / |Δ(p)|`. Let `H` be a subgroup of the deck group, and
let an algebraic cover `X` of `ℂ^σ ∖ {δ = 0}` dominate `Y / H`. Then `H` is the stabiliser of a
moderate function (`exists_stabilizer_eq_of_dominated`).

Take a component of the fibre product of `Y / H` and `X`, and the sum over its points above `y` of a
regular function whose poles along `δ = 0` are cleared by a power of `δ`. This is holomorphic in `y`
off `δ = 0` and locally bounded, so it extends by Riemann's theorem. Used in
`Lib.Complex.Multivalued.RiemannExistence`.
-/

open MvPolynomial Set Filter Topology MulAction RiemannDomain

variable {σ : Type} [Fintype σ] {p : UniversalCover σ} {H : Subgroup (deck p)} {x : p.Y}

namespace UniversalCover

variable {X : Type*} [TopologicalSpace X] {q : RiemannDomain X (σ → ℂ)}

open Classical in
/-- **Traces are moderate.** Let `q : X → ℂ^σ` be a finite covering off a hypersurface `δ = 0` that
does not contain `p x`, let `F` be holomorphic on `X` and of polynomial growth, and let `C` be a
union of components of the fibre product of `Y` and `X`. The sum of `F` over the points of `C` above
`y` agrees off `δ = 0` with a moderate function of `y` (holomorphic, of polynomial growth in
`‖p‖` and `1 / |Δ(p)|`). -/
theorem exists_moderateGrowth_eq_finsum {k : Type*} [Field k] [Algebra k ℂ] {δ : MvPolynomial σ k}
    (covering : IsCoveringMapOn q {ξ | aeval ξ δ ≠ 0}) (off : aeval (p x) δ ≠ 0)
    (finite : ∀ ξ, (q ⁻¹' {ξ}).Finite) {F} (hF : F ∈ q.moderateGrowth q) {C : Set (p.Y × X)}
    (closed : ∀ {ζ ζ'}, JoinedIn {ζ | p ζ.1 = q ζ.2} ζ ζ' → ζ ∈ C → ζ' ∈ C) :
    ∃ g : p.holomorphic, g.1 ∈ p.moderateGrowth ∧ ∀ y, aeval (p y) δ ≠ 0 →
      g.1 y = ∑ᶠ u ∈ q ⁻¹' {p y}, if (y, u) ∈ C then F u else 0 := by
  -- Let `c` be the universal covering off both hypersurfaces. Its branches `j` to `Y` reach all
  -- points off `δ = 0`, and its finitely many branches `e` to `X` number the fibres.
  obtain ⟨c, c_eq : c.discr = p.discr * δ.map (algebraMap k ℂ)⟩ := exists_universalCover
    (mul_ne_zero p.discr_ne_zero (ne_zero_of_map ((aeval_map_algebraMap ..).trans_ne off)))
  have hp : IsCoveringMapOn p c.base := p.isCoveringMapOn.mono (by simp +contextual [c_eq])
  have hq : IsCoveringMapOn q c.base := covering.mono (by simp +contextual [c_eq, aeval_def])
  have reaches {y} (off : aeval (p y) δ ≠ 0) : ∃ j : c.Branch p, y ∈ range j :=
    c.exists_branch_apply_eq hp (by simpa [c_eq, p.eval_discr_ne_zero] using! off)
  have numbers (j : c.Branch p) (a) : BijOn (fun e : c.Branch q ↦ e a) univ (q ⁻¹' {p (j a)}) :=
    j.apply_eq a ▸ c.bijOn_branch hq a
  have := c.finite_branch hq finite
  have := Fintype.ofFinite (c.Branch q)
  -- The image of `(j, e)` lies in one component. So along `j` the sum `f` has fixed terms, those of
  -- the branches `e` for which this image lies in `C`.
  have joined (j : c.Branch p) (e : c.Branch q) (a b) :
      JoinedIn {ζ | p ζ.1 = q ζ.2} (j a, e a) (j b, e b) :=
    ⟨(PathConnectedSpace.somePath a b).map (j.1.prodMk e.1).continuous,
      fun _ ↦ (j.apply_eq _).trans (e.apply_eq _).symm⟩
  let f (y) := ∑ᶠ u ∈ q ⁻¹' {p y}, if (y, u) ∈ C then F u else 0
  have sum (j : c.Branch p) (a) :
      f (j a) = ∑ e : c.Branch q with ∀ b, (j b, e b) ∈ C, F (e a) := by
    rw [Finset.sum_filter, ← finsum_eq_sum_of_fintype, ← finsum_mem_univ]
    refine (finsum_mem_eq_of_bijOn _ (numbers j a) fun e _ ↦ ?_).symm
    exact if_congr ⟨(· a), fun mem b ↦ closed (joined j e a b) mem⟩ rfl rfl
  -- Hence it is holomorphic off `δ = 0`, and it grows as `F` does.
  have holomorphic (y) (off : aeval (p y) δ ≠ 0) : AnalyticAt ℂ (f ∘ p.sheet y) (p y) := by
    obtain ⟨j, a, rfl⟩ := reaches off
    have along : c.Holomorphic fun a ↦ f (j a) := by
      simpa only [sum] using .sum fun e _ ↦ hF.1.comp e.1.continuous e.holomorphic
    -- The branch `j` takes sheets to sheets.
    exact j.apply_eq a ▸ (along a).congr ((j.comp_sheet a).fun_comp f)
  obtain ⟨n, F_le⟩ := hF.2.exists_le_pow
  have growth (y) (off : aeval (p y) δ ≠ 0) : ‖f y‖ ≤ ∑ _ : c.Branch q, (2 + ‖p y‖) ^ n := by
    obtain ⟨j, a, rfl⟩ := reaches off
    grw [sum, norm_sum_le, Finset.filter_subset]
    exact Finset.sum_le_sum fun e _ ↦ F_le _ _ (by simp) (by simp [Branch.apply_eq])
  -- Extend it by Riemann's theorem.
  have := p.continuous
  have := p.discr.isPolyBounded_exhaustion (l := ⊤) p
  obtain ⟨g, hg, eq, g_le⟩ := exists_holomorphic_extension (p.holomorphic_aeval δ)
    (Function.ne_iff.2 ⟨x, off⟩) holomorphic (by fun_prop) growth
  exact ⟨⟨g, hg⟩, ⟨hg, .of_le (by fun_prop) (.of_forall g_le)⟩, eq⟩

end UniversalCover

variable {k B : Type*} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] {z : σ → B}
  {Δ : MvPolynomial σ k} (hz : Algebra.FiniteEtaleAway z Δ)

open ComplexPoint

local notation "q" => Algebra.IsEtaleCoordinates.domain (Algebra.FiniteEtaleAway.etale hz)

/-- Let `B` be finite étale over `k[z, 1 / Δ]`. Some holomorphic function on its complex points that
grows polynomially in `z` is not zero at `w` and zero on the rest of the fibre. -/
theorem ComplexPoint.exists_ne_zero_and_eq_zero_on_fiber (w : ComplexPoint k B) :
    ∃ F ∈ (q).moderateGrowth q, F w ≠ 0 ∧ ∀ u ≠ w, q u = q w → F u = 0 := by
  -- The separability idempotent gives such a combination `F` of members of `B`. Clear its poles by
  -- a power of `Δ`.
  classical
  obtain ⟨S, diagonal⟩ := exists_sum_mul_eq_indicator_diagonal hz.etale
  let F (u : ComplexPoint k B) := ∑ s ∈ S, w s.1 * u s.2
  have hF : (q).Holomorphic F := .sum fun _ _ ↦ (holomorphic_const _).mul (holomorphic_apply _ _)
  obtain ⟨N, growth⟩ := Δ.exists_isPolyBounded_mul_pow (g := q) (f := F)
    (.sum fun s _ ↦ (isPolyBounded_apply hz s.2).const_mul _)
  have cleared : (fun u ↦ F u * aeval (q u) Δ ^ N) ∈ (q).moderateGrowth q :=
    ⟨fun u ↦ (hF u).mul (((q).holomorphic_aeval _ u).pow N), growth.of_le (by simp)⟩
  have off : aeval (q w) Δ ≠ 0 := aeval_ne_zero hz w
  exact ⟨_, cleared, by simp [F, diagonal w w rfl, off],
    fun u ne above ↦ by simp [F, diagonal w u above, ne]⟩

/-- **A cover that an algebraic cover dominates is defined by a moderate function.** Let `B` be
finite étale over `k[z, 1 / Δ]`, with a complex point `w` over `p x`. Suppose that its component
dominates `Y / H`: if the image in the base of a loop `μ` at `w` lifts to a path `β` from `x` to
`γ x`, then `γ ∈ H`. Then `H` is the stabiliser of a moderate function. -/
theorem UniversalCover.exists_stabilizer_eq_of_dominated {w : ComplexPoint k B} (above : q w = p x)
    (loops : ∀ (γ : deck p) (β : Path x (γ • x)) (μ : Path w w),
      (∀ r, p (β r) = q (μ r)) → γ ∈ H) :
    ∃ f : p.holomorphic, f.1 ∈ p.moderateGrowth ∧ stabilizer (deck p) f = H := by
  -- Let `C` be the `H`-orbit of the component of `(x, w)` in the fibre product `Z`. It is
  -- invariant, and it contains `(γ x, w)` only for `γ ∈ H`.
  classical
  let Z := {ζ : p.Y × ComplexPoint k B | p ζ.1 = q ζ.2}
  let C := {ζ : p.Y × ComplexPoint k B | ∃ y ∈ orbit H ζ.1, JoinedIn Z (x, w) (y, ζ.2)}
  have invariant (h : H) (y u) : (h.1 • y, u) ∈ C ↔ (y, u) ∈ C := by simp [C, ← H.smul_def]
  have closed {ζ ζ'} : JoinedIn Z ζ ζ' → ζ ∈ C → ζ' ∈ C := by
    rintro ⟨β, in_Z⟩ ⟨_, ⟨h, rfl⟩, joined⟩
    have moved : JoinedIn Z (h • ζ.1, ζ.2) (h • ζ'.1, ζ'.2) :=
      ⟨β.map (f := Prod.map (h.1 • ·) id) (by fun_prop), by simpa [Z] using in_Z⟩
    exact ⟨_, mem_orbit _ h, joined.trans moved⟩
  have detects (γ : deck p) : (γ • x, w) ∈ C → γ ∈ H := by
    rintro ⟨_, ⟨h, rfl⟩, path, in_Z⟩
    exact (mul_mem_cancel_left h.2).1
      (loops (h * γ) (path.map continuous_fst) (path.map continuous_snd) in_Z)
  -- Let `F` vanish on the fibre of `w` but for `w`, and let `f` be its trace over `C`.
  obtain ⟨F, hF, ne, zero⟩ := exists_ne_zero_and_eq_zero_on_fiber hz w
  have off : aeval (p x) Δ ≠ 0 := above ▸ aeval_ne_zero hz w
  obtain ⟨f, moderate, trace⟩ :=
    exists_moderateGrowth_eq_finsum (ComplexPoint.isCoveringMapOn hz) off
    (finite_fiber hz) hF closed
  refine ⟨f, moderate, le_antisymm (fun γ (fixes : γ • f = f) ↦ ?_) fun h mem ↦ Subtype.ext ?_⟩
  · -- Over `p x` only the point `w` counts.
    have value (y) (hy : p y = p x) : f.1 y ≠ 0 ↔ (y, w) ∈ C := by
      rw [trace y (hy ▸ off), hy, finsum_mem_def, finsum_eq_single _ w] <;>
        simp +contextual [ne, zero, ← above]
    have start : f.1 x ≠ 0 := (value x rfl).2 ⟨x, mem_orbit_self x, .refl above.symm⟩
    have same : f.1 (γ⁻¹ • x) = f.1 x := congr(($fixes).1 x)
    exact inv_mem_iff.1 (detects _ ((value _ (by simp)).1 (same.trans_ne start)))
  · -- The trace is invariant off `Δ = 0`, so everywhere.
    have fixed (h : H) (y) (off : aeval (p y) Δ ≠ 0) : f.1 (h.1 • y) = f.1 y := by
      simp [trace, off, invariant]
    have dense := (p.holomorphic_aeval Δ).dense_ne_zero (Function.ne_iff.2 ⟨x, off⟩)
    exact Continuous.ext_on dense (by fun_prop) (by fun_prop) (fixed ⟨h, mem⟩⁻¹)
