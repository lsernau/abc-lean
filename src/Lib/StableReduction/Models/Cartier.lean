import Lib.StableReduction.Models.Hartogs
import Lib.Curve.Divisor.RiemannRoch

/-!
# Cartier divisors on a model and their sections

This file compares the sections of a divisor on a model of a curve with its sections on the special
fibre. Let `L / K` be a function field of one variable, `K` algebraically closed, `W` a valuation
ring of `K`, and `M` a model: the normalisation of `ℙ¹_W` along a function. A component of its
special fibre is a valuation ring `V` of `L`, a branch is a place of the residue field of a
component, and a closed point is identified with its local ring in `L`. A Cartier divisor `D`
(`Model.CartierDivisor`) has no vertical part; it induces divisors `D.generic` on the generic fibre
and `D.special V` on each component.

The main result is that a divisor of negative degree on every component has no nonzero section on
the special fibre (`CartierDivisor.hasNoFibreSection_of_deg_neg`), since a section reduces on each
component to a section of the induced divisor. If `D` has no such section, a function is no larger
along the components than its polar parts, taken modulo `D` at each closed point
(`HasNoFibreSection.exists_norm_le_norm_sub`), so Mittag-Leffler problems with integral data that
are solvable on the generic fibre have integral solutions
(`HasNoFibreSection.exists_isLocalSection_sub`). `Models.Degree` builds on this file.

Reference: Green, Roquette, An introduction to Deuring's theory of constant reductions, 2021, Thm
13, Thm 17 (one component).
-/

open IsLocalRing FunctionField Polynomial

noncomputable section

namespace Curve

variable {K L : Type*} [Field K] {W : ValuationSubring K} [Field L] [Algebra K L]

/-! ### Orders and values on a branch -/

namespace Branch

variable {b : Branch W L} {x : L}

/-- A function whose reduction has nonzero order at a branch is a unit of the valuation ring of its
component. -/
theorem isUnitIn_of_ord_ne_zero (hx : b.ord x ≠ 0) : IsUnitIn b.1.ring x :=
  (isGauss_of_ord_ne_zero hx).isUnitIn

/-- A function whose reduction has an order at a branch, so is nonzero, is a unit of the valuation
ring of its component. -/
theorem isUnitIn_of_redValuation_eq {n : ℤ} (hx : b.redValuation x = .exp n) :
    IsUnitIn b.1.ring x :=
  b.1.red_ne_zero_iff.1 (b.2.ne_zero_of_valuation_eq hx)

/-- Orders at a branch subtract in a quotient. -/
theorem redValuation_div {y : L} {m n : ℤ} (hx : b.redValuation x = .exp m)
    (hy : b.redValuation y = .exp n) : b.redValuation (x / y) = .exp (m - n) := by
  rw [WithZero.exp_sub, ← hx, ← hy, ← map_div₀,
    ← b.1.red_div (isUnitIn_of_redValuation_eq hx).mem (isUnitIn_of_redValuation_eq hy)]

/-- A function that vanishes at a branch is a non-unit of its valuation ring. -/
theorem valuation_lt_one_of_ord_pos (hx : 0 < b.ord x) : b.ring.valuation x < 1 :=
  b.valuation_lt_one_iff.2
    ⟨(isUnitIn_of_ord_ne_zero hx.ne').mem, b.2.valuation_lt_one_of_ord_pos hx⟩

/-- A function is a unit of the valuation ring of a branch if and only if its reduction is nonzero
and has order zero at the branch. -/
theorem valuation_eq_one_iff : b.ring.valuation x = 1 ↔ b.redValuation x = 1 := by
  have mem (order : b.redValuation x = 1) : x ∈ b.1.ring :=
    (isUnitIn_of_redValuation_eq (n := 0) order).mem
  rw [eq_iff_le_not_lt, b.ring.valuation_le_one_iff, b.mem_ring_iff, b.valuation_lt_one_iff]
  grind -- by `mem`

/-- Multiplying a function integral along a component by a unit of the valuation ring of one of its
branches does not change the order at that branch. -/
theorem ord_mul_of_valuation_eq_one {u : L} (hx : x ∈ b.1.ring) (hu : b.ring.valuation u = 1) :
    b.ord (x * u) = b.ord x := by
  have mem : u ∈ b.1.ring := b.ring_le_component_ring (b.ring.mem_of_valuation_le_one u hu.le)
  simp [Branch.ord, b.1.red.map_mul hx mem, Place.ord, Valuation.ord, valuation_eq_one_iff.1 hu]

end Branch

/-! ### Functions regular at a point of a model -/

namespace Model

variable {M : Model W L}

/-- A closed point that is no node lies on one branch only. -/
theorem branchesAt_eq_singleton {b : Branch W L} (hb : b.1 ∈ M.components)
    (smooth : M.point b ∉ M.nodes) : M.branchesAt (M.point b) = {b} :=
  (Set.not_nontrivial_iff.1 smooth).eq_singleton_of_mem ⟨hb, rfl⟩

/-- A function regular at a closed point, whose reduction does not vanish at some branch through
that point, is a unit of its local ring. -/
theorem isUnitIn_of_redValuation_eq_one {b : Branch W L} {x : L} (hx : x ∈ M.point b)
    (order : b.redValuation x = 1) : IsUnitIn (M.point b) x :=
  (isUnitIn_point_iff hx).2 (b.valuation_eq_one_iff.2 order)

variable [IsAlgClosed K] [IsFunctionField K L]

/-- A function regular at a closed point, with a nonzero value there, is a unit of its local
ring. -/
theorem isUnitIn_of_value_ne_zero {b : Branch W L} {x : L} (hx : x ∈ M.point b)
    (ne : b.value x ≠ 0) : IsUnitIn (M.point b) x :=
  ((dominates_localRing b.liesOver).valuation_lt_one_iff_not_isUnitIn hx).not_left.1
    ((b.value_eq_zero_iff (point_subset_ring b hx)).not.1 ne)

/-- A function regular at the specialisation of `Q` is regular at `Q`. -/
theorem ord_nonneg_of_mem_sp {Q : Place K L} {x : L} (hx : x ∈ M.sp Q) : 0 ≤ Q.ord x :=
  Q.valuation_le_one_iff.mp (sp_subset_ring Q hx)

open Classical in
variable (M) in
/-- The part of the divisor of `x` in the formal fibre of the closed point `p`, that is, at the
places that specialise to `p`. For example `u - v` at a node `u v = γ²` has the zeros
`u = v = ±γ`. -/
def divAt (p : Subalgebra W L) (x : L) : Divisor K L := (div K x).filter (M.sp · = p)

/-! ### Sections over the special fibre -/

section Sections

variable {D D' : Divisor K L} {p : Subalgebra W L} {b : Branch W L} {s t : L}
    {x : ∀ V : ConstantReduction W L, V.Residue}

theorem IsReductionOfSectionAt.mono (hx : M.IsReductionOfSectionAt D p x)
    (le : ∀ Q, M.sp Q = p → D Q ≤ D' Q) : M.IsReductionOfSectionAt D' p x :=
  hx.imp fun _ ↦ .imp_left (·.mono le)

/-- The product of local sections of `D` and `D'` at `p` is a local section of `D + D'` at `p`. -/
theorem IsLocalSection.mul (hs : M.IsLocalSection D p s) (ht : M.IsLocalSection D' p t) :
    M.IsLocalSection (D + D') p (s * t) where
  integral b hb := mul_mem (hs.integral b hb) (ht.integral b hb)
  le Q hQ := by simpa using mul_le_mul' (hs.le Q hQ) (ht.le Q hQ)

/-- A local section of a divisor `D ≤ 0` at a closed point is regular there. -/
theorem IsLocalSection.mem_point (hs : M.IsLocalSection D (M.point b) s) (hD : D ≤ 0) :
    s ∈ M.point b :=
  mem_point_iff.2 (hs.mono fun Q _ ↦ hD Q)

/-- A local section of `D` at `p` vanishes at each place above `p` where `D` is negative. -/
theorem IsLocalSection.valuation_lt_one (hs : M.IsLocalSection D p s) {Q : Place K L}
    (hQ : M.sp Q = p) (neg : D Q < 0) : Q.1 s < 1 :=
  (hs.le Q hQ).trans_lt (WithZero.exp_lt_exp.2 neg)

/-- A local section of `-Q` at the specialisation of `Q` vanishes there. -/
theorem IsReductionOfSectionAt.valuation_lt_one {Q : Place K L}
    (hx : M.IsReductionOfSectionAt (-.single Q 1) (M.point b) x) (hb : b.1 ∈ M.components)
    (hQ : M.sp Q = M.point b) : b.2.1 (x b.1) < 1 := by
  obtain ⟨s, hs, red_eq⟩ := hx
  rw [← red_eq b ⟨hb, rfl⟩]
  exact redValuation_lt_one_of_sp_eq hQ (hs.mem_point (by simp)) (hs.valuation_lt_one hQ (by simp))

namespace HasNoFibreSection

variable (hD : M.HasNoFibreSection D)
include hD

/-- **The maximum principle.** Let `D` have no nonzero section on the special fibre, and for each
closed point `p` let the poles of `s p` be bounded by `D` at the places that specialise to `p`. Take
a function `y V` for each component `V`. Then the norm of any `y V` along `V` (its valuation at `V`)
is at most that of some `y V' - s p` along a component `V'` through `p`. -/
theorem exists_norm_le_norm_sub {s : Subalgebra W L → L}
    (poles : ∀ Q : Place K L, Q.1 (s (M.sp Q)) ≤ .exp (D Q)) (y : ConstantReduction W L → L)
    {V : ConstantReduction W L} (hV : V ∈ M.components) :
    ∃ p, ∃ b ∈ M.branchesAt p, V.norm (y V) ≤ b.1.norm (y b.1 - s p) := by
  -- Otherwise divide `y` by a constant `c` so that its largest norm is one, at `V'`.
  by_contra! smaller
  obtain ⟨V', hV', largest⟩ := M.components.exists_max_image (fun V ↦ V.norm (y V)) ⟨V, hV⟩
  obtain ⟨c, size⟩ := W.valuation_surjective (V'.norm (y V'))
  rw [← size] at largest
  have pos : 0 < W.valuation c :=
    (zero_le.trans_lt (smaller _ ⟨V, Classical.arbitrary _⟩ ⟨hV, rfl⟩)).trans_le (largest V hV)
  have mem (U) (hU : U ∈ M.components) : c⁻¹ • y U ∈ U.ring := U.inv_smul_mem_ring (largest U hU)
  -- At a point `p` it has the same reduction as `s p / c`. So it reduces to a nonzero section.
  have regular (p) : M.IsReductionOfSectionAt D p fun V ↦ V.red (c⁻¹ • y V) := by
    have close (a) (ha : a ∈ M.branchesAt p) : a.1.norm (c⁻¹ • y a.1 - c⁻¹ • s p) < 1 := by
      rw [← smul_sub, a.1.norm_smul, map_inv₀, inv_mul_lt_one₀ pos]
      exact (smaller p a ha).trans_le (largest V hV)
    have integral (a) (ha : a ∈ M.branchesAt p) : c⁻¹ • s p ∈ a.1.ring := by
      simpa using sub_mem (mem _ ha.1) (a.1.norm_le_one_iff.1 (close a ha).le)
    exact ⟨_, ⟨integral, fun Q hQ ↦ by grw [Q.valuation_smul_le, ← hQ, poles]⟩, fun a ha ↦
      ((a.1.red_eq_red_iff (mem _ ha.1) (integral a ha)).2 (close a ha)).symm⟩
  have unit : V'.norm (c⁻¹ • y V') = 1 := by simp [V'.norm_smul, ← size, pos.ne']
  have zero : V'.red (c⁻¹ • y V') = 0 := hD _ regular V' hV'
  exact V'.red_ne_zero_iff.2 (V'.norm_eq_one_iff.1 unit) zero

/-- A divisor with no nonzero section on the special fibre has none on the generic fibre. -/
theorem sections_eq_bot : D.sections = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ ↦ ?_
  obtain ⟨V, hV⟩ := M.components_nonempty
  -- The maximum principle with `y = s = φ` bounds the norm of `φ` by that of `φ - φ = 0`.
  obtain ⟨p, b, -, le⟩ : ∃ p, ∃ b ∈ M.branchesAt p, V.norm φ ≤ b.1.norm (φ - φ) :=
    hD.exists_norm_le_norm_sub (s := fun _ ↦ φ) hφ (fun _ ↦ φ) hV
  have zero : V.norm φ = 0 := by simpa using le
  exact V.norm.zero_iff.1 zero

/-- **Mittag-Leffler problems are solvable over `W`.** Let `D` have no nonzero section on the
special fibre. For each closed point `p` let `t p` be integral along the components through `p`, and
let the repartition `α` be `t p` at the places that specialise to `p`. If `α` lies in `A(D) + L`,
then some `φ` is integral along every component, and `φ - t p` is a local section of `D` at each
`p`. -/
theorem exists_isLocalSection_sub {α : repartitions K L} (solvable : α ∈ D.approximable)
    {t : Subalgebra W L → L} (eq : ∀ Q, α.1 Q = t (M.sp Q))
    (integral : ∀ p, ∀ b ∈ M.branchesAt p, t p ∈ b.1.ring) :
    ∃ φ, (∀ V ∈ M.components, φ ∈ V.ring) ∧ ∀ p, M.IsLocalSection D p (φ - t p) := by
  -- A solution on the generic fibre is integral by the maximum principle.
  obtain ⟨φ, polar⟩ := Divisor.mem_approximable.1 solvable
  simp only [eq] at polar
  have mem (V) (hV : V ∈ M.components) : φ ∈ V.ring :=
    have ⟨p, b, hb, le⟩ := hD.exists_norm_le_norm_sub (s := (φ - t ·)) polar (fun _ ↦ φ) hV
    V.norm_le_one_iff.1 (le.trans (by simpa [b.1.norm_le_one_iff] using integral p b hb))
  exact ⟨φ, mem, fun p ↦
    { integral b hb := sub_mem (mem _ hb.1) (integral p b hb)
      le Q hQ := hQ ▸ polar Q }⟩

end HasNoFibreSection

end Sections

/-! ### Operations on Cartier divisors -/

namespace CartierDivisor

/-- The local generator of a Cartier divisor at a closed point is a unit along the components
through that point. -/
theorem isUnitIn_gen (D : M.CartierDivisor) {b : Branch W L} (hb : b.1 ∈ M.components) :
    IsUnitIn b.1.ring (D.gen (M.point b)) :=
  b.isUnitIn_of_redValuation_eq (D.redValuation_gen b hb)

/-- The zero divisor has the local generator `1` at every point. -/
@[simps zero_gen zero_generic zero_special]
instance : Zero M.CartierDivisor where
  zero :=
    { gen _ := 1
      generic := 0
      special _ := 0
      valuation_gen_sp Q := by simp
      redValuation_gen b _ := by simp [Branch.redValuation] }

/-- The sum of Cartier divisors multiplies their local generators. -/
@[simps add_gen add_generic add_special]
instance : Add M.CartierDivisor where
  add D D' :=
    { gen p := D.gen p * D'.gen p
      generic := D.generic + D'.generic
      special V := D.special V + D'.special V
      valuation_gen_sp Q := by simp [valuation_gen_sp]
      redValuation_gen b hb := by
        simp [← redValuation_gen _ b hb, Branch.redValuation,
          b.1.red.map_mul (D.isUnitIn_gen hb).mem (D'.isUnitIn_gen hb).mem] }

/-- The multiple `n • D` has the `n`-th powers of the local generators of `D`. -/
@[simps smul_gen smul_generic smul_special]
instance : SMul ℤ M.CartierDivisor where
  smul n D :=
    { gen p := D.gen p ^ n
      generic := n • D.generic
      special V := n • D.special V
      valuation_gen_sp Q := by simp [valuation_gen_sp, ← WithZero.exp_zsmul]
      redValuation_gen b hb := by
        simp [Branch.redValuation, b.1.red_zpow (D.isUnitIn_gen hb), D.redValuation_gen b hb,
          ← WithZero.exp_zsmul] }

open Classical in
/-- The Cartier divisor of poles of `f`, when `M` is the normalisation of `ℙ¹_W` along `f`: the
pull-back of the section at infinity. Its sheaf of sections is generated by `1` where `f` is
regular, and by `f` elsewhere. -/
def poles {f : L} (hf : M.IsNormalizationAlong f) : M.CartierDivisor where
  gen p := if f ∈ p then 1 else f
  generic := Curve.poles K f
  special V := Curve.poles (ResidueField W) (V.red f)
  valuation_gen_sp Q := by
    split_ifs with regular
    · simp [poles_apply, ord_nonneg_of_mem_sp regular]
    · simp [exp_poles, not_lt.1 (mt hf.mem_sp regular)]
  redValuation_gen b hb := by
    split_ifs with regular
    · simp [exp_poles, Branch.redValuation, redValuation_le_one_of_mem_point regular]
    · have pole : ¬b.redValuation f ≤ 1 := fun le ↦
        regular (hf.mem_localRing ⟨(hf.mem_components_iff.1 hb).mem_ring, le⟩)
      simp [exp_poles, (not_le.1 pole).le]

open Classical in
/-- The Cartier divisor whose sheaf of sections is generated by `s p` at each closed point `p` of
the finite set `B`, and by `1` at the others. Near `p ∈ B` it is `-div (s p)`. It has no vertical
part because `s p` is assumed to be a unit along the components through `p`. -/
@[simps]
def ofLocalGenerators {B : Finset (Subalgebra W L)} {s : Subalgebra W L → L}
    (hs : ∀ p ∈ B, ∀ b ∈ M.branchesAt p, IsUnitIn b.1.ring (s p)) : M.CartierDivisor where
  gen p := if p ∈ B then s p else 1
  generic := -∑ p ∈ B, M.divAt p (s p)
  special V := ∑ p ∈ B, (-div (ResidueField W) (V.red (s p))).filter (M.point ⟨V, ·⟩ = p)
  valuation_gen_sp Q := by
    obtain ⟨b, hb⟩ := M.exists_point_eq_sp Q
    split_ifs with mem
    · simp [divAt, Finsupp.filter_apply, mem, Q.valuation_eq_exp_neg_ord (hs _ mem b hb).ne_zero]
    · simp [divAt, Finsupp.filter_apply, mem]
  redValuation_gen b hb := by
    split_ifs with mem
    · simp [Finsupp.filter_apply, mem,
        b.2.valuation_eq_exp_neg_ord (b.1.red_ne_zero_iff.2 (hs _ mem b ⟨hb, rfl⟩))]
    · simp [Finsupp.filter_apply, mem, Branch.redValuation]

/-- On the normalisation of `ℙ¹_W` along `f`, the divisor of poles of `f` has positive degree on
every component. -/
theorem _root_.Curve.Model.IsNormalizationAlong.deg_special_poles_pos {f : L}
    (hf : M.IsNormalizationAlong f) :
    ∀ V ∈ M.components, 0 < ((poles hf).special V).deg := fun V hV ↦
  have gauss : Transcendental (ResidueField W) (V.red f) := hf.mem_components_iff.mp hV
  deg_poles_pos gauss

variable (D : M.CartierDivisor)

/-- If `H` has positive degree on every component, then for all large `n` the degree of `n H + D` on
each component `V` exceeds a given bound `d V`. -/
theorem eventually_lt_deg_special {H : M.CartierDivisor}
    (pos : ∀ V ∈ M.components, 0 < (H.special V).deg)
    (d : ConstantReduction W L → ℤ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ V ∈ M.components, d V < (((n : ℤ) • H + D).special V).deg := by
  refine (Filter.eventually_all_finset _).mpr fun V hV ↦ ?_
  -- The degree `n deg H + deg D` on `V` tends to infinity.
  simpa using (Filter.tendsto_atTop_add_const_right _ (D.special V).deg
    (tendsto_natCast_atTop_atTop.atTop_mul_const' (pos V hV))).eventually_gt_atTop (d V)

/-! ### Sections of a Cartier divisor -/

/-- **Hartogs' lemma** for a Cartier divisor. The local sections of `D` at a closed point are the
regular multiples of the local generator. -/
theorem div_gen_mem_point_iff {x : L} {b : Branch W L} :
    x / D.gen (M.point b) ∈ M.point b ↔ M.IsLocalSection D.generic (M.point b) x := by
  set t := D.gen (M.point b) with ht
  have vertical (c) (hc : c ∈ M.branchesAt (M.point b)) : x / t ∈ c.1.ring ↔ x ∈ c.1.ring := by
    simp [← c.1.norm_le_one_iff, ht, ← hc.2, c.1.norm_eq_one_iff.2 (D.isUnitIn_gen hc.1)]
  have horizontal (Q) (hQ : M.sp Q = M.point b) : x / t ∈ Q.ring ↔ Q.1 x ≤ .exp (D.generic Q) := by
    rw [Q.mem_ring_iff, map_div₀, ht, ← hQ, D.valuation_gen_sp, div_le_one₀ WithZero.exp_pos]
  rw [mem_point_iff, isLocalSection_iff, isLocalSection_iff]
  exact and_congr (forall₂_congr vertical) (forall₂_congr horizontal)

/-- A function is a section of `D` over the model if and only if it is a regular multiple of the
local generator at every closed point of the special fibre. -/
theorem mem_sections_iff {x : L} : x ∈ M.sections D.generic ↔
    ∀ b : Branch W L, b.1 ∈ M.components → x / D.gen (M.point b) ∈ M.point b := by
  simp only [div_gen_mem_point_iff]
  refine ⟨fun hx b _ ↦ isLocalSection_of_mem_sections hx _, fun regular ↦ ?_⟩
  rw [mem_sections]
  refine ⟨fun Q ↦ ?_, fun V hV ↦ ?_⟩
  · -- The pole at `Q` is bounded, since `Q` specialises to the point under some branch.
    obtain ⟨b, hb, point_eq⟩ := M.exists_point_eq_sp Q
    exact (regular b hb).le Q point_eq.symm
  · -- Integrality along `V` is seen at the point under any branch of `V`.
    let b : Branch W L := ⟨V, Classical.arbitrary _⟩
    exact (regular b hV).integral b ⟨hV, rfl⟩

variable {D} in
/-- If `x` is a local section of `D.generic` at the closed point under a branch `b`, then the pole
of its reduction at `b` is bounded by the divisor `D.special` induced on the component of `b`. -/
theorem redValuation_le {b : Branch W L} (hb : b.1 ∈ M.components) {x : L}
    (hx : M.IsLocalSection D.generic (M.point b) x) :
    b.redValuation x ≤ .exp (D.special b.1 b.2) := by
  rw [← div_le_one₀ WithZero.exp_pos, ← D.redValuation_gen b hb, ← map_div₀,
    ← b.1.red_div (hx.integral b ⟨hb, rfl⟩) (D.isUnitIn_gen hb)]
  exact redValuation_le_one_of_mem_point (D.div_gen_mem_point_iff.2 hx)

/-- A Cartier divisor of negative degree on every component has no nonzero section on the special
fibre. -/
theorem hasNoFibreSection_of_deg_neg (deg_neg : ∀ V ∈ M.components, (D.special V).deg < 0) :
    M.HasNoFibreSection D.generic := by
  intro x hx V hV
  -- It suffices that `x V` is a section of `D.special V`, which has negative degree.
  refine (Divisor.sections_eq_bot_of_deg_neg (deg_neg V hV)).le fun P ↦ ?_
  obtain ⟨s, hs, red_eq⟩ := hx (M.point ⟨V, P⟩)
  calc P.1 (x V) = P.1 (V.red s) := by rw [red_eq ⟨V, P⟩ ⟨hV, rfl⟩]
    _ ≤ .exp (D.special V P) := redValuation_le (b := ⟨V, P⟩) hV hs

variable {D} in
/-- Let `D` have degree at most zero on the component `V`. If `x` is a local section of `D` at every
closed point of `V` and has nonzero reduction on `V`, then `x` generates the sheaf of sections of
`D` at every closed point of `V`. -/
theorem isUnitIn_div_gen_of_deg_nonpos {x : L} {V : ConstantReduction W L} (hV : V ∈ M.components)
    (nonpos : (D.special V).deg ≤ 0) (regular : ∀ P, x / D.gen (M.point ⟨V, P⟩) ∈ M.point ⟨V, P⟩)
    (unit : IsUnitIn V.ring x) (P) : IsUnitIn (M.point ⟨V, P⟩) (x / D.gen (M.point ⟨V, P⟩)) := by
  -- The divisor of zeros of the reduction is effective of degree at most zero.
  have ne : V.red x ≠ 0 := V.red_ne_zero_iff.2 unit
  have mem : V.red x ∈ (D.special V).sections := fun P ↦
    redValuation_le (b := ⟨V, P⟩) hV (D.div_gen_mem_point_iff.1 (regular P))
  have zeros : 0 = div _ (V.red x) + D.special V :=
    Divisor.eq_of_le_of_deg_le ((Divisor.mem_sections_iff_div_add_nonneg ne).1 mem) (by simpa)
  have order : -P.ord (V.red x) = D.special V P := by
    simpa [neg_eq_iff_add_eq_zero] using congr($zeros P).symm
  refine isUnitIn_of_redValuation_eq_one (regular P) ?_
  simpa [order] using Branch.redValuation_div (b := ⟨V, P⟩) (P.valuation_eq_exp_neg_ord ne)
    (D.redValuation_gen _ hV)

end CartierDivisor

end Model

end Curve

