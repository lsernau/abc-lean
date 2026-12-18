import Lib.Hermitian.HodgeSystem.PhragmenLindelof
import Lib.MixedDomain.Analytic.Gauge
import Lib.MixedDomain.Reduction.Near

/-!
# Mixed period maps and normal functions

This file defines period maps to a mixed domain and proves the analytic step of the theorem of the
fixed part. The domain has points `(y, v, s)` in `𝔢_ℝ × V_ℝ × W_ℂ`. A mixed period map `f`
(`MixedPeriodMap`) is an equivariant holomorphic map to it from a covering space with deck group
`G`, of moderate growth along the fibres. Its pure points `y` define a Hodge local system on the
graded Lie algebra `ℝ w ⊕ 𝔢 ⊕ V ⊕ W` (`graded`). Every translate of `v` in `V` is a normal function
of slow growth (`isNormalFunction`), and `t = Im s` is invariant. So, if `G` has finite index among
all deck transformations, the one-form `w ↦ (dv w, dt (i w))` is rigid, also for a finite family of
period maps (`isRigidForm`): its images in Hodge local systems have no equivariant primitives but
constants. This is used in `Lib.MixedDomain.Monodromy.FixedPart`.

Reference: André, *Mumford–Tate groups of mixed Hodge structures and the theorem of the fixed part*,
1992; cf. Gao, *Towards the André–Oort conjecture for mixed Shimura varieties*, 2017 (arXiv
1310.1302), Theorem 8.1.
-/

open Matrix Set Complex Asymptotics

noncomputable section

namespace UniversalCover

variable {σ : Type} [Fintype σ] {p : UniversalCover σ} {G : Subgroup (deck p)}
  {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β}

/-! ### Mixed period maps -/

variable (p G M) in
/-- A period map to the mixed domain of `M`: a holomorphic map from the cover `Y` that is
equivariant for a representation of the deck group `G` by integral automorphisms, and of moderate
growth in the fibre directions. It is modelled on the lift of an algebraic map to the mixed Shimura
variety. -/
structure MixedPeriodMap where
  /-- The underlying map. -/
  toFun : p.Y → M.Point
  /-- The monodromy representation, by integral automorphisms. -/
  ρ : G →* M.Aut
  /-- The map is holomorphic in the local coordinates of the cover at every point. -/
  isHolomorphicMap : ∀ x, M.IsHolomorphicMap (toFun ∘ p.sheet x) (p.sheet x).source
  /-- The map is equivariant for the deck group and the monodromy. -/
  map_smul : ∀ (γ : G) x, toFun (γ • x) = ρ γ • toFun x
  /-- The size of the values along the fibres is at most `-log |d|` plus a multiple of the logarithm
  of the exhaustion, for some holomorphic `d` without zeros. -/
  hasPluriharmonicMajorant : p.HasPluriharmonicMajorant fun x => (toFun x).fibreSize

instance : CoeFun (p.MixedPeriodMap G M) fun _ => p.Y → M.Point := ⟨MixedPeriodMap.toFun⟩

namespace MixedPeriodMap

open PolarizedMixedDatum

variable (f : p.MixedPeriodMap G M)

theorem mem_domain (x : p.Y) : f x ∈ M.domain := by
  simpa using (f.isHolomorphicMap x).mapsTo (p.mem_sheet_source x)

/-- The variation of Hodge structure on the associated graded `ℝ w ⊕ 𝔢 ⊕ V ⊕ W` of the Lie algebra
along `x ↦ y`, where `f x = (y, v, s)`. The monodromy acts by its linear part. The point `y` of the
hermitian domain is called the pure point of `f x`. -/
def graded : p.HodgeLocalSystem G M.Index where
  ρ := (Aut.linearMatrix ℝ).comp f.ρ
  K x := M.adMatrix ℝ (.mk 0 ((2 : ℝ) • (f x).y) 0 0)
  H x := M.gradedHodgeForm (f x).y
  k := _
  isHodgeMetricAt x _ := isHodgeMetricAt_gradedHodgeForm (f.isHolomorphicMap x).pure
  invariant γ x := f.map_smul γ x ▸ (f.ρ γ).transpose_mul_gradedHodgeForm_mul _
  integral γ i j := ⟨_, congrFun₂ (f.ρ γ).map_linearMatrix i j⟩

/-- The growth along the torus: `Im s = O(r)`, where `r` is the size of `f x = (y, v, s)` along the
fibres (`Point.fibreSize`). -/
theorem im_s_isBigO : (fun x => im ∘ (f x).s) =O[⊤] fun x => (f x).fibreSize :=
  .of_norm_le fun x => Point.norm_im_le_fibreSize (f.mem_domain x)

theorem analyticAt : p.Analytic ℝ f :=
  fun x => (f.isHolomorphicMap x).analyticOnNhd _ (p.mem_sheet_source x)

/-- Let `o` be a point of the hermitian domain and `b ∈ V_ℝ`. The holomorphic coordinate along the
abelian fibre (`abelianFibreCoord`), in the chart at `o`, of the translate of `f x` by `b` is
`O(√r)`. Here `r = fibreSize (f x)` measures how far out `f x` lies in the fibres. -/
theorem isBigO_abelianFibreCoord {o} (ho : o ∈ M.pure.domain) (b) :
    (fun x => ((f x).translate b 0).abelianFibreCoord o) =O[⊤] fun x => √(f x).fibreSize := by
  -- The coordinate `ζ` in the chart at the base point is `O(√r)`. The vectors `b + v` and
  -- `w = b + ζ` are congruent modulo `F⁰ V`, so they have one projection.
  let τ := GrowthScale.slowest
  obtain ⟨s, size, o_le⟩ := ((M.eventually_sizeLE τ).and (τ.eventually_le ‖o‖)).exists
  let r (x : p.Y) := (f x).fibreSize
  let ζ (x : p.Y) := (f x).abelianFibreCoord M.pure.base
  have ζ_le : ζ =O[⊤] fun x => √(r x) :=
    .of_const_mul_right (.of_norm_le fun x => size.norm_abelianFibreCoord_le (f.mem_domain x))
  let w (x : p.Y) := ofReal ∘ b + ζ x
  have w_le : w =O[⊤] fun x => √(r x) := (f.hasPluriharmonicMajorant.const_isBigO _).add ζ_le
  have same (x) : ((f x).translate b 0).abelianFibreCoord o =
      M.abelianFibreProj o (f x).y *ᵥ w x := by
    rw [mulVec_add, Point.abelianFibreProj_mulVec_abelianFibreCoord M.pure.base_mem_domain
      (f.mem_domain x) ho]
    simp [Point.translate, Point.abelianFibreCoord, mulVec_add]
  -- The projection is bounded.
  have bounded (x) : ‖M.abelianFibreProj o (f x).y *ᵥ w x‖ ≤ τ (s + 19) * ‖w x‖ :=
    size.norm_abelianFibreProj_mulVec_le (f.mem_domain x) ho o_le (w x)
  simpa only [same] using (isBigO_of_le' _ bounded).trans w_le

/-! ### Normal functions and the connection form -/

/-- Write the values of the mixed period map `f` as `(y, v, s)`, where `v ∈ V_ℝ` is the real
coordinate in the period lattice of the abelian variety over `y`. Let `r` have a pluriharmonic
majorant and bound the size of `f` along the fibres (`Point.fibreSize`) up to a factor. For each
constant `a ∈ V_ℝ` the section `v + a` of the variation on `ℝ w ⊕ 𝔢 ⊕ V ⊕ W` (`graded`) is a normal
function of slow growth compared with `r`. -/
theorem isNormalFunction {r : p.Y → ℝ} (hr : p.HasPluriharmonicMajorant r)
    (le : (fun x => (f x).fibreSize) =O[⊤] r) (a : α ⊕ α → ℝ) :
    f.graded.IsNormalFunction r fun x => LieAlg.mk 0 0 ((f x).v + a) 0 := by
  -- Take the abelian coordinate `ζ = O(√r)` of the translate of `f` by `a`.
  intro o
  let ζ (x) := ((f x).translate a 0).abelianFibreCoord (f o).y
  have slow : ζ =O[⊤] fun x => √(r x) := (f.isBigO_abelianFibreCoord (f.mem_domain o) a).trans
    (le.sqrt fun x => zero_le_one.trans (hr.one_le x))
  have holomorphic : p.Holomorphic ζ := fun x =>
    (Point.isHolomorphic_abelianFibreCoord (f.mem_domain o)).analyticOnNhd_comp
      ((f.isHolomorphicMap x).translate a 0) _ (p.mem_sheet_source x)
  -- Its real part satisfies the equation for a normal function.
  have critical (x) : M.fibreHodgeForm (f x).y *ᵥ ((f x).v + a - re ∘ ζ x) =
      M.fibreHodgeForm (f o).y *ᵥ re ∘ ζ x := by
    simpa [ζ, Point.translate, add_comm] using Point.fibreHodgeForm_mulVec_sub_re
      (p := (f x).translate a 0) (f.mem_domain o) (f.mem_domain x)
  -- Embed `V` by `e`. The metric is block diagonal, and the other blocks give `0 = 0`.
  let e : _ →ₗ[ℂ] M.LieAlg ℂ :=
    IsLinearMap.mk' (.mk 0 0 · 0) (by constructor <;> intros <;> ext <;> simp)
  refine ⟨_, holomorphic.map e, (e.toContinuousLinearMap.isBigO_comp ..).trans slow, fun x => ?_⟩
  simpa [e, graded, gradedHodgeForm, LieAlg.mk, funext_iff, mulVec, dotProduct] using critical x

/-- The coordinate `v` of a point `(y, v, s)` along the abelian fibre, as a vector of `P_ℝ`. -/
def _root_.PolarizedMixedDatum.Point.abelianPart : M.Point →ₗ[ℝ] M.LieAlg ℝ :=
  IsLinearMap.mk' (.mk 0 0 ·.v 0) (by constructor <;> intros <;> ext <;> simp)

/-- The coordinate `t = Im s` of a point `(y, v, s)` along the torus, as a vector of `P_ℝ`. -/
def _root_.PolarizedMixedDatum.Point.toricPart : M.Point →ₗ[ℝ] M.LieAlg ℝ :=
  IsLinearMap.mk' (.mk 0 0 0 <| im ∘ ·.s) (by constructor <;> intros <;> ext <;> simp)

/-- The abelian coordinate is equivariant up to the translation part of the monodromy. -/
theorem abelianPart_smul (γ x) : (f (γ • x)).abelianPart - f.graded.ρ γ *ᵥ (f x).abelianPart =
    (f.ρ γ • (0 : M.Point)).abelianPart := by
  ext1 <;> simp [Point.abelianPart, map_smul, graded, Aut.linearMatrix_mulVec]

theorem toricPart_smul (γ : G) (x) : (f (γ • x)).toricPart = (f x).toricPart := by
  simp [Point.toricPart, map_smul, Aut.im_s_smul, -Aut.s_smul]

theorem mulVec_toricPart (γ) (q : M.Point) : f.graded.ρ γ *ᵥ q.toricPart = q.toricPart := by
  simp [Point.toricPart, graded, Aut.linearMatrix_mulVec]

/-- The vector `(dv b, dt c)` of `V_ℝ ⊕ W_ℝ ⊆ P_ℝ`, where `f = (y, v, s)` and `t = Im s`. For
`c = i b` it is the logarithmic derivative of the translation by `(v, Re s)`, the unipotent part of
the flat connection. The two directions are kept apart to control `dv` and `dt` separately. -/
def connection (x : p.Y) (b c : σ → ℂ) : M.LieAlg ℝ :=
  .mk 0 0 (p.fderiv ℝ f x b).v (im ∘ (p.fderiv ℝ f x c).s)

/-- If `G` has finite index in the deck group, the connection forms of finitely many period maps
`F j` on one cover together form a rigid one-form: an equivariant primitive of its image in a Hodge
local system is constant. -/
theorem isRigidForm [G.FiniteIndex] {J : Type} [Fintype J] [Nonempty J]
    (F : J → p.MixedPeriodMap G M) :
    IsRigidForm (fun γ a j => (F j).graded.ρ γ *ᵥ a j) fun x b c j => (F j).connection x b c := by
  -- Let `L` map the product of the graded systems to `R`, and let `u` be the primitive. Let `g` be
  -- the tuple of the points, `v` and `t` the images of its abelian and toric coordinates, and let
  -- `r` bound the sizes of the points.
  intro κ _ _ R L u intertwines analytic equivariant primitive x b c
  let v := L ∘ₗ Point.abelianPart.compLeft J
  let t := L ∘ₗ Point.toricPart.compLeft J
  let g (x j) := F j x
  have hg : p.Analytic ℝ g := fun x => .pi fun j => (F j).analyticAt x
  obtain ⟨r, hr, le⟩ : ∃ r, p.HasPluriharmonicMajorant r ∧
      ∀ j, (fun x => (F j x).fibreSize) =O[⊤] r :=
    HasPluriharmonicMajorant.exists_forall_isBigO fun j => (F j).hasPluriharmonicMajorant
  -- The section `v` is equivariant modulo the range of `v`. Each translate of it is the image of a
  -- tuple of normal functions.
  have affine (γ x) : v (g (γ • x)) - R.ρ γ *ᵥ v (g x) ∈ v.range := by
    simp only [v, LinearMap.comp_apply, intertwines, ← map_sub]
    exact ⟨_, congrArg L (funext fun j => (F j).abelianPart_smul γ x).symm⟩
  have normal : ∀ l ∈ v.range, R.IsNormalFunction r fun x => v (g x) + l := by
    rintro _ ⟨q, rfl⟩
    simp only [← map_add]
    exact .map (fun j => (F j).isNormalFunction hr (le j) (q j).v) intertwines
  -- The function `t` is invariant, has invariant values, and is `O(r)`.
  have fixed (γ x) : R.ρ γ *ᵥ t (g x) = t (g x) :=
    (intertwines ..).trans (congrArg L (funext fun j => (F j).mulVec_toricPart γ _))
  have invariant (γ x) : t (g (γ • x)) = t (g x) :=
    congrArg L (funext fun j => (F j).toricPart_smul γ x)
  have growth : (t <| g ·) =O[⊤] r := (L.toContinuousLinearMap.isBigO_comp ..).trans <| by
    simpa [Point.toricPart, LieAlg.mk, isBigO_pi, isBigO_zero, -isBigO_top] using
      fun j => (F j).im_s_isBigO.trans (le j)
  -- The image of the connection form is `dv(b) + dt(c)`. It is exact, so `dv = dt = 0`.
  have form (x b c) : L (fun j => (F j).connection x b c) =
      p.fderiv ℝ (v <| g ·) x b + p.fderiv ℝ (t <| g ·) x c := by
    have component (j w) : p.fderiv ℝ (F j) x w = p.fderiv ℝ g x w j := hg.fderiv_map (.proj j) ..
    have parts (j) : (F j).connection x b c =
        (p.fderiv ℝ g x b j).abelianPart + (p.fderiv ℝ g x c j).toricPart := by
      ext1 <;> simp [Point.abelianPart, Point.toricPart, connection, component]
    simp only [hg.fderiv_map, parts]
    exact L.map_add ..
  have zero (w) : p.fderiv ℝ (v <| g ·) x w = 0 ∧ p.fderiv ℝ (t <| g ·) x w = 0 :=
    HodgeLocalSystem.fderiv_eq_zero_of_isNormalFunction hr (hg.map t) fixed invariant growth
      (hg.map v) affine normal analytic equivariant (by simpa only [form] using primitive) x w
  simp only [form, zero, add_zero]

end MixedPeriodMap

end UniversalCover
