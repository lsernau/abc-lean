import Lib.AxSchanuel.Closure
import Lib.MixedDomain.Monodromy.AdjointPart

/-!
# Mixed period maps are moderate families

This file checks a hypothesis of the Ax–Schanuel theorem for maps to the domain of a mixed datum
`M`. The Hodge cocharacters `μ` of its points make that domain a period domain (`periodDomain`, in
`Lib.MixedDomain.Analytic.Holomorphic`). A mixed period map is an equivariant holomorphic map to it
from a covering space of an algebraic variety, with integral monodromy and moderate growth in the
fibre directions.

If it is equivariant under a subgroup of finite index in the deck group, such a map satisfies a
form of André's theorem of the fixed part (`isModerateFamily`). Its Harish-Chandra coordinates at
some base point are quotients of holomorphic functions of polynomial growth
(`exists_mem_moderateQuotients`), because their imaginary parts are bounded above by a pluriharmonic
function, up to a logarithmic term. `New.Mixed.ThetaModel.Moderate` uses these results for theta
models.

Reference: André, *Mumford–Tate groups of mixed Hodge structures and the theorem of the fixed part*,
1992, §5, Theorem 1; Gao, *Towards the André–Oort conjecture for mixed Shimura varieties*, 2017
(arXiv 1310.1302), Theorems 3.6, 8.1.
-/

open Filter Matrix Set

noncomputable section

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β}

namespace UniversalCover

open PolarizedMixedDatum

variable {σ : Type} [Fintype σ] {p : UniversalCover σ} {G : Subgroup (deck p)}

open Complex in
/-- Let `n ≥ 1` be a real function on the cover such that `exp n * |d|` has polynomial growth in the
exhaustion, for some holomorphic `d` without zeros (`HasPluriharmonicMajorant`). A holomorphic
function `f` with `Im f ≤ C n` everywhere, for a constant `C > 0`, is a quotient of two holomorphic
functions of such growth (`moderateQuotients`). -/
theorem HasPluriharmonicMajorant.mem_moderateQuotients {n : p.Y → ℝ}
    (hn : p.HasPluriharmonicMajorant n) {f : p.Y → ℂ}
    (hf : p.Holomorphic f) {C : ℝ} (pos : 0 < C) (f_le : ∀ x, (f x).im ≤ C * n x) :
    ⟨f, hf⟩ ∈ p.moderateQuotients := by
  -- Let `s z = (e z - e a) / (z - a)` be the slope of an exponential at a value `a` of `f`.
  obtain ⟨x₀⟩ : Nonempty p.Y := inferInstance
  let a := f x₀
  let e z := exp (-I / C * z)
  let s := dslope e a
  have hs (z) : AnalyticAt ℂ s z := .dslope (by fun_prop) a
  have s_ne : s a ≠ 0 := by simp (disch := fun_prop) [s, e, deriv_cexp, pos.ne']
  -- As `|e f| ≤ exp n`, both `s f` and `f s f` are at most a power of `exp n`.
  obtain ⟨N, le⟩ := (isPolyBounded_dslope (t := e) (a := a) (by fun_prop)).exists_le_pow
  have s_le (x) : ‖s (f x)‖ * (1 + ‖f x‖) ≤ (n x).exp ^ N :=
    le_of_abs_le <| le (f x) _ (by linarith [Real.add_one_le_exp (n x), hn.one_le x]) <| by
      simpa [e, norm_exp, neg_div, ← div_eq_inv_mul, div_le_iff₀' pos] using f_le x
  -- So they have polynomial growth after multiplication by `d ^ N`, and `D` is a denominator.
  obtain ⟨d, hd, ne, moderate⟩ := hn.2
  let D := d ^ N * s ∘ f
  have hD : p.Holomorphic D := fun x => ((hd x).pow N).mul (hf.comp_left (fun _ => hs _) x)
  have absorbs {g} (hg : p.Holomorphic g) (g_le : ∀ x, ‖g x‖ ≤ 1 + ‖f x‖) : D *
      g ∈ p.moderateGrowth := by
    refine ⟨hD.mul hg, (moderate.pow N).of_le (.of_forall fun x => ?_)⟩
    grw [mul_pow, ← s_le, ← g_le]
    simp [D, mul_comm, mul_left_comm]
  have denominator : D ∈ p.moderateGrowth := mul_one D ▸ absorbs (p.holomorphic_const 1) (by simp)
  have D_ne : D ≠ 0 := Function.ne_iff.2 ⟨x₀, by simpa [D, ne]⟩
  exact mem_moderateQuotients_iff.2
    ⟨⟨D, hD⟩, Subtype.coe_ne_coe.1 D_ne, denominator, absorbs hf (by simp)⟩

namespace MixedPeriodMap

variable (F : p.MixedPeriodMap G M)

/-- For some point `o` of the domain, every component of the Harish-Chandra coordinate at `o` of a
mixed period map is a quotient of two holomorphic functions of polynomial growth. -/
theorem exists_mem_moderateQuotients :
    ∃ o ∈ M.domain, ∀ i, ∃ Z ∈ p.moderateQuotients, ∀ x, Z.1 x = o.coord (F x) i := by
  -- The size along the fibres majorises the imaginary part of the coordinate at the base point.
  let σ : GrowthScale := .slowest
  obtain ⟨s, size⟩ := (M.eventually_sizeLE σ).exists
  let o : M.Point := .mk M.pure.base 0 0
  have ho : o ∈ M.domain := M.pure.base_mem_domain
  have holomorphic (i) : p.Holomorphic (fun x => o.coord (F x) i) :=
    ((M.periodDomain.isHolomorphic_coord ho).linear_comp (.proj i)).holomorphic_comp
      F.isHolomorphicMap
  have im_le (i x) : (o.coord (F x) i).im ≤ σ (s + 14) * (F x).fibreSize :=
    size.im_coord_le (F.mem_domain x) i
  exact ⟨o, ho, fun i => ⟨_, F.hasPluriharmonicMajorant.mem_moderateQuotients (holomorphic i)
    (σ.cast_pos _) (im_le i), fun _ => rfl⟩⟩

/-- **A form of André's theorem of the fixed part.** Let `F` be a mixed period map, equivariant
under a subgroup `G` of finite index in the deck group. The differences of the Hodge cocharacters of
the values of `F` act through the algebra generated by the monodromy, and their brackets with an
operator lie in the span of its conjugates by the monodromy. So the Hodge structure varies only
through the monodromy. With the growth of its coordinates, `F` is a moderate family. -/
theorem isModerateFamily [G.FiniteIndex] :
    M.periodDomain.IsModerateFamily p ((M.adjointRep ℂ).comp F.ρ)
      fun x => ⟨F x, F.mem_domain x⟩ where
  mulVec_lie γ := adjointRep_mulVec_lie _
  μ_smul γ x := by simpa [F.map_smul] using (F.ρ γ).μ_smul (F x)
  rational γ := ⟨(M.adjointRep ℤ (F.ρ γ)).map (↑), by
    simpa [Function.comp_def] using! map_adjointRep (F.ρ γ)⟩
  adjoint_mem := F.adMatrix_μ_sub_mem_adjoin
  -- This is the theorem for the pair of period maps `F`, `F`.
  lie_mem := F.adMatrix_mul_sub_mul_mem_span F
  exists_coord := F.exists_mem_moderateQuotients

end MixedPeriodMap

end UniversalCover
