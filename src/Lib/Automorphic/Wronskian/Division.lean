import Lib.Automorphic.BailyBorel.EtaleLocus
import Lib.Automorphic.Series.Poincare
import Lib.Complex.Holomorphic.Division
import Lib.LinearAlgebra.Determinant.Bounds

/-!
# Division among holomorphic functions of polynomial growth

This file constructs holomorphic functions that vanish on an orbit except at one point, and from
them cusp forms. The domain is hermitian symmetric of dimension `N = D.dim`, and `f` has growth `a`
if it is holomorphic and `O((1 + ‖y‖) ^ a)`. Let `t_0, …, t_N` have growth `a`. Hadamard's lemma
gives their Bezoutian `G(y, x)` (`Chart.bezoutian`): it has polynomial growth on the product, is
their Wronskian at `x = y`, and vanishes at all `x ≠ y` where `t(x)` is a multiple of `t(y)`. If
this Wronskian is not zero at `y`, then with linear forms in `t` it isolates `y` on any line of
values (`Chart.exists_ne_zero_and_eq_zero_on_line`).

If `G(y, ·)` vanishes at `γ y` for all `γ ≠ 1`, its Poincaré series has one term at
`y`. Hence a projective model, whose coordinates have polynomial growth, is given near `y` by forms
of large weight and bounded Petersson norm (`Model.exists_mul_mem_boundedForms`). The file is used
to separate points by forms (`Lib.Automorphic.Series.Separation`) and to write models locally as
linear projections of cusp forms (`New.Shimura.SmallForms.Model.Size`).
-/

open Matrix Set

namespace HermitianDatum

variable {n a k : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {x y : Fin n → ℝ}
  {f G : (Fin n → ℝ) → ℂ} {t : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ}

/-! ### Hadamard's lemma -/

namespace Chart

open SeveralVariables

variable (c : D.Chart)

/-- The row `(f(y), g_1, …, g_N)`, where `g_p` is the mean of `∂_p f` over the segment from `y` to
`x` in the chart. For `x = y` it is the first jet; in one variable `g_1` is the slope of a
secant. -/
noncomputable def secantJet (f : (Fin n → ℝ) → ℂ) (y x : Fin n → ℝ) : Fin (D.dim + 1) → ℂ :=
  Fin.cons (f y) fun p => meanFDeriv (f ∘ c.point) (c.coord y) (c.coord x) (Pi.single p 1)

theorem secantJet_self : c.secantJet f y y = c.firstJet f y := by
  simp [secantJet, firstJet, meanFDeriv, partialDeriv]

/-- **Hadamard's lemma**: `f(x) = f(y) + ∑ g_p (z_p(x) - z_p(y))`, with the coordinates `z_p`. -/
theorem secantJet_dotProduct (hf : D.IsHolomorphic f) (hy : y ∈ D.domain) (hx : x ∈ D.domain) :
    c.secantJet f y x ⬝ᵥ Fin.cons 1 (c.coord x - c.coord y) = f x := by
  have hadamard := eq_add_meanFDeriv c.convex_target (c.isHolomorphic_iff.1 hf) (c.coord_mem hy)
    (c.coord_mem hx)
  rw [pi_eq_sum_univ' (_ - _)] at hadamard
  simpa [secantJet, dotProduct, Fin.sum_univ_succ, c.point_coord hx, c.point_coord hy, mul_comm]
    using hadamard.symm

/-- The mean of `∂_l f` over a segment is holomorphic in the end points, here moved by holomorphic
maps `α` and `β`. -/
theorem analyticOnNhd_secantJet (hf : D.IsHolomorphic f) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {α β : E → Fin n → ℝ} {s} (hα : D.IsHolomorphicMap α s)
    (hβ : D.IsHolomorphicMap β s) (l) :
    AnalyticOnNhd ℂ (fun z => c.secantJet f (α z) (β z) (.succ l)) s :=
  have ends : AnalyticOnNhd ℂ (fun z => (c.coord (α z), c.coord (β z))) s :=
    (c.isHolomorphic_coord.analyticOnNhd_comp hα).prod (c.isHolomorphic_coord.analyticOnNhd_comp hβ)
  have mean := (analyticOnNhd_meanFDeriv c.convex_target (c.isHolomorphic_iff.1 hf)).comp ends
    fun _ hz => ⟨c.coord_mem (hα.mapsTo hz), c.coord_mem (hβ.mapsTo hz)⟩
  (ContinuousLinearMap.apply ℂ ℂ (Pi.single l 1 : _ → ℂ)).comp_analyticOnNhd mean

/-- Let `f` be holomorphic and `O((1 + ‖y‖) ^ a)`. The entries of its row `secantJet`, the value
`f(y)` and the means of the `∂_l f` over the segment from `y` to `x`, are holomorphic and
`O((1 + ‖p‖) ^ (a + 1))` in the point `p = (y, x)` of the product. -/
theorem secantJet_mem_growthLE (hf : f ∈ D.growthLE a) (l) :
    (fun p => c.secantJet f (p ∘ Fin.castAdd n) (p ∘ Fin.natAdd n) l) ∈
      (D.prod D).growthLE (a + 1) := by
  -- The first entry is `f(y)`. The others are means of derivatives, which Cauchy's estimate bounds.
  cases l using Fin.cases with
  | zero =>
    -- This is `f` composed with the first projection.
    simpa only [Function.comp_def, map_submatrix_one_mulVec] using! growthLE_mono a.le_succ
      (isMorphism_fst.comp_mem_growthLE hf)
  | succ l =>
    obtain ⟨C, cauchy⟩ := c.exists_norm_fderiv_le hf
    refine mem_growthLE_of_le
      ⟨fun hβ => c.analyticOnNhd_secantJet hf.1 hβ.fst hβ.snd l⟩ C fun p hp => ?_
    obtain ⟨hy, hx⟩ := mem_domain_prod.1 hp
    set y := p ∘ Fin.castAdd n
    set x := p ∘ Fin.natAdd n
    calc ‖c.secantJet f y x l.succ‖ ≤ ‖meanFDeriv (f ∘ c.point) (c.coord y) (c.coord x)‖ :=
          ContinuousLinearMap.unit_le_opNorm _ _ (by simp [Pi.norm_single])
      _ ≤ C * (1 + ‖p‖) ^ (a + 1) :=
          norm_meanFDeriv_le (cauchy _ y ⟨hy, pi_norm_comp_le ..⟩ x ⟨hx, pi_norm_comp_le ..⟩)

/-- The Bezoutian of `N + 1` functions: the determinant of their rows `secantJet`. For two functions
of one variable it is `(t₀(y) t₁(x) - t₁(y) t₀(x)) / (x - y)`. It isolates `y` in its fibre if
the Wronskian is not zero at `y`. -/
noncomputable def bezoutian (t : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ) (y x : Fin n → ℝ) : ℂ :=
  (of fun i => c.secantJet (t i) y x).det

/-- On the diagonal the Bezoutian is the Wronskian. -/
theorem bezoutian_self : c.bezoutian t y y = c.wronskian t y := by
  simp only [bezoutian, secantJet_self]
  rfl

/-- The Bezoutian of functions of growth `a` has growth `(N + 1) (a + 1)` on the product. -/
theorem bezoutian_mem (ht : ∀ i, t i ∈ D.growthLE a) :
    (fun p => c.bezoutian t (p ∘ Fin.castAdd n) (p ∘ Fin.natAdd n)) ∈
      (D.prod D).growthLE ((D.dim + 1) * (a + 1)) := by
  -- It is the determinant of a matrix of functions of growth `a + 1`.
  let T := of fun i l p => c.secantJet (t i) (p ∘ Fin.castAdd n) (p ∘ Fin.natAdd n) l
  have det_mem : T.det ∈ (D.prod D).growthLE (∑ _, (a + 1) + ∑ _, 0) :=
    det_mem_graded_sum_add_sum _ fun i l => c.secantJet_mem_growthLE (ht i) l
  convert det_mem using 1
  · simp
  · exact funext fun p => ((Pi.evalRingHom (fun _ => ℂ) p).map_det T).symm

/-- For fixed `y` the Bezoutian has the same growth in `x`. -/
theorem bezoutian_apply_mem (ht : ∀ i, t i ∈ D.growthLE a) (hy : y ∈ D.domain) :
    c.bezoutian t y ∈ D.growthLE ((D.dim + 1) * (a + 1)) := by
  simpa only [Function.comp_def, Fin.append_left, Fin.append_right] using!
    comp_append_mem_growthLE (c.bezoutian_mem ht) hy

/-- **The Bezoutian vanishes on a fibre**: at all `x ≠ y` where `t(x)` is a multiple of `t(y)`. -/
theorem bezoutian_eq_zero (ht : ∀ i, D.IsHolomorphic (t i)) (hy : y ∈ D.domain) (hx : x ∈ D.domain)
    (ne : x ≠ y) {s : ℂ} (fibre : ∀ i, t i x = s * t i y) : c.bezoutian t y x = 0 := by
  -- The matrix takes `(1, z(x) - z(y))` to `t(x)` and `(s, 0)` to `s t(y)`, so it kills their
  -- difference.
  refine exists_mulVec_eq_zero_iff.1 ⟨Fin.cons 1 (c.coord x - c.coord y) - Pi.single 0 s,
    fun zero => ne ?_, funext fun i => ?_⟩
  · have same : c.coord x = c.coord y := funext fun p => by
      simpa [sub_eq_zero] using congrFun zero p.succ
    rw [← c.point_coord hx, same, c.point_coord hy]
  · simpa [mulVec, c.secantJet_dotProduct (ht i) hy hx, sub_eq_zero, mul_comm s] using! fibre i

/-- **Isolating a point on a line.** Let `t_0, …, t_N` have growth `a` and nonzero Wronskian at `y`.
For every vector `v`, some function of growth `(n + 1) (a + 1)` is nonzero at `y` and vanishes at
all other points `x` where `t(x)` is a multiple of `v`. -/
theorem exists_ne_zero_and_eq_zero_on_line (ht : ∀ i, t i ∈ D.growthLE a) (hy : y ∈ D.domain)
    (etale : c.wronskian t y ≠ 0) (v : Fin (D.dim + 1) → ℂ) :
    ∃ h ∈ D.growthLE ((n + 1) * (a + 1)), h y ≠ 0 ∧
      ∀ x ∈ D.domain, x ≠ y → (∃ s : ℂ, ∀ i, t i x = s * v i) → h x = 0 := by
  by_cases through : ∃ b : ℂ, v = b • (t · y)
  · -- The line passes through `t(y)`, and the Bezoutian serves.
    obtain ⟨b, rfl⟩ := through
    refine ⟨c.bezoutian t y, growthLE_mono (by simp [dim_le_rank]) (c.bezoutian_apply_mem ht hy),
      c.bezoutian_self.trans_ne etale, fun x hx ne ⟨s, line⟩ => ?_⟩
    exact c.bezoutian_eq_zero (ht · |>.1) hy hx ne (s := s * b) (by simp [line, mul_assoc])
  · -- The line lies on a hyperplane that misses `t(y)`.
    obtain ⟨p, q, minor⟩ : ∃ p q, v p * t q y ≠ v q * t p y := by
      simpa [Pi.exists_eq_smul_iff_forall_mul_eq (ne_zero_of_wronskian_ne_zero etale)]
        using through
    refine ⟨v p • t q - v q • t p, ?_, sub_ne_zero.2 minor, fun x _ _ ⟨s, line⟩ => ?_⟩
    · exact growthLE_mono (by lia)
        (sub_mem (Submodule.smul_mem _ _ (ht q)) (Submodule.smul_mem _ _ (ht p)))
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, line]
      ring

/-- **Cramer's rule** for `N + 2` functions `T_o`: their rows `secantJet` satisfy a linear relation,
in which the coefficient of `T_o` is, up to sign, the Bezoutian of the other functions. -/
theorem sum_bezoutian_smul_secantJet (T : Fin (D.dim + 2) → (Fin n → ℝ) → ℂ) :
    ∑ o : Fin _, ((-1) ^ (o : ℕ) * c.bezoutian (T ∘ o.succAbove) y x) • c.secantJet
      (T o) y x = 0 := by
  -- Repeat the column `l` in front of the rows, and expand the determinant along it.
  ext l
  let M : Matrix _ (Fin (D.dim + 2)) ℂ :=
    of fun o => Fin.cons (c.secantJet (T o) y x l) (c.secantJet (T o) y x)
  have repeated : M.det = 0 := det_zero_of_column_eq l.succ_ne_zero fun _ => rfl
  rw [det_succ_column_zero] at repeated
  simpa [M, mul_right_comm, bezoutian, submatrix] using repeated

end Chart

/-! ### Functions that isolate a point in its orbit -/

/-- A group of level three acts freely: each `γ ≠ 1` moves `y`. -/
theorem act_ne_of_ne_one (three : Γ ≤ D.congruenceSubgroup 3) (hy : y ∈ D.domain) {γ : Γ}
    (ne : γ ≠ 1) : γ.1 • y ≠ y :=
  fun fixed => ne (Subtype.ext (eq_one_of_act_eq le_rfl (three γ.2) hy fixed))

/-- If `G` vanishes at `γ y` for all `γ ≠ 1`, its Poincaré series of any weight has the value `G(y)`
at `y`. -/
theorem poincareSeries_eq_of_forall_eq_zero (zero : ∀ γ : Γ, γ ≠ 1 → G (γ.1 • y) = 0)
    (hy : y ∈ D.domain) : D.poincareSeries Γ k G y = G y := by
  refine (tsum_eq_single 1 fun γ ne => slash_eq_zero (zero γ ne)).trans ?_
  simp [slash_one hy]

/-- Let the coordinates of a model have growth `a`. For each `y` in the domain some `G` of growth
`(n + 1) (a + 1)` is `1` at `y` and zero at the other points of the orbit. Poincaré series of
multiples of `G` then give forms with prescribed values at `y`. -/
theorem Model.exists_eq_one_and_eq_zero_on_orbit (P : D.Model)
    (growth : ∀ i, (P.θ · i) ∈ D.growthLE a) (hy : y ∈ D.domain) :
    ∃ G ∈ D.growthLE ((n + 1) * (a + 1)),
      G y = 1 ∧ ∀ γ : P.Γ, γ ≠ 1 → G (γ.1 • y) = 0 := by
  -- Choose coordinates `θ (J j)` with nonzero Wronskian at `y`. The orbit lies in their fibre.
  obtain ⟨J, etale⟩ := P.exists_wronskian_ne_zero D.fixedChart hy
  obtain ⟨G, hG, G_ne, on_line⟩ := D.fixedChart.exists_ne_zero_and_eq_zero_on_line
    (fun j => growth (J j)) hy etale fun j => P.θ y (J j)
  have zero (γ : P.Γ) (ne : γ ≠ 1) : G (γ.1 • y) = 0 :=
    have ⟨s, _, eq⟩ := P.proportional_act γ.2 hy
    on_line _ (act_mem_domain γ.1 hy) (act_ne_of_ne_one P.le_congruenceSubgroup hy ne)
      ⟨s, fun j => congrFun eq (J j)⟩
  exact ⟨(G y)⁻¹ • G, Submodule.smul_mem _ _ hG, inv_mul_cancel₀ G_ne,
    fun γ hγ => by simp [zero γ hγ]⟩

/-- **Models are given by bounded forms.** Let the coordinates `θ_i` of a model have growth `a`. For
each `y` in the domain there is `v` with `v(y) = 1` such that all `v θ_i` are forms of weight `k`
with bounded Petersson norm. The lower bound on `k` makes the Poincaré series of functions of growth
`(n + 1) (a + 1) + a` converge. -/
theorem Model.exists_mul_mem_boundedForms (P : D.Model) (growth : ∀ i, (P.θ · i) ∈ D.growthLE a)
    (hk : (n + 1) * (a + 1) + a + 4 * n ^ 2 ≤ k) (hy : y ∈ D.domain) :
    ∃ v : (Fin n → ℝ) → ℂ, (∀ i, v * (P.θ · i) ∈ D.boundedForms P.Γ k) ∧ v y = 1 := by
  -- Let `G` be `1` at `y` and zero on the rest of the orbit. The terms of the series of `G θ` at
  -- `x` are multiples of `θ x`, so the series is `v θ`.
  obtain ⟨G, hG, G_eq, zero⟩ := P.exists_eq_one_and_eq_zero_on_orbit growth hy
  choose! m _ moved using fun γ (hγ : γ ∈ P.Γ) x (hx : x ∈ D.domain) => P.proportional_act hγ hx
  let v (x) := ∑' γ : P.Γ, D.slash k (D.realMatrix γ) G x * m γ x
  have series_eq (x) (hx : x ∈ D.domain) (i) :
      D.poincareSeries P.Γ k (G * (P.θ · i)) x = v x * P.θ x i := by
    rw [← tsum_mul_right]
    refine tsum_congr fun γ => ?_
    simp [slash, ← aut_smul_def, moved γ γ.2 x hx, Function.comp_def, div_mul_eq_mul_div, mul_assoc]
  refine ⟨v, fun i => ?bounded, ?value⟩
  case bounded =>
    have series_mem : D.poincareSeries P.Γ k (G * (P.θ · i)) ∈ D.boundedForms P.Γ k :=
      poincareSeries_mem_boundedForms hk (SetLike.mul_mem_graded hG (growth i))
    exact mem_boundedForms_of_eqOn series_mem fun x hx => series_eq x hx i
  case value =>
    -- At `y` only the term of `γ = 1` in the series is nonzero.
    refine smul_left_injective ℂ (P.ne_zero y hy) (funext fun i => ?_)
    calc v y * P.θ y i = D.poincareSeries P.Γ k (G * (P.θ · i)) y := (series_eq y hy i).symm
      _ = G y * P.θ y i :=
        poincareSeries_eq_of_forall_eq_zero (fun γ ne => mul_eq_zero_of_left (zero γ ne) _) hy
      _ = 1 * P.θ y i := by rw [G_eq]

end HermitianDatum
