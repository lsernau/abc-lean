import Lib.Curve.VectorField.TangentField
import Lib.StableReduction.Stability.Dualising

/-!
# Residue discs from a vector field

This file gives two criteria for a function to be the coordinate of a residue disc: the set of
places that specialise to a smooth point of a model. Here `L / K` is a function field of one
variable, and `K` is algebraically closed with a valuation ring `W`. First, if `a` is regular at a
closed point and `x` is a place above it, then `a - a(x)` is a coordinate if `da` generates the
dualising sheaf there (`Model.isResidueDisc_sub`).

Second, let `Spec B → Spec A` be a family of curves with a vector field `δ`, and let `ρ : B → L`
restrict functions to one curve, on which `df = δ(f) θ` for a form `θ` (`IsTangentField`). Let each
`f ∈ B` have a value `f(x) ∈ W` at a place `x` where `δ` does not vanish. In residue characteristic
zero, for `B` of finite type over `A`, there is a residue disc with centre `x` and a coordinate `u`
with `du = θ` at `x` (`IsTangentField.exists_isResidueDisc`). One takes `u = (b - b(x)) / d`, where
`d = (δ b)(x)` is the largest of the values `(δ g)(x)` for generators `g` of `B`, and applies the
first criterion on the model of their difference quotients `(g - g(x)) / d`. The criteria are used
in `Reduction.Good`, `Weierstrass.Good` and `SharpMordell.Family.CotangentLine`.

Reference: Bosch, Lütkebohmert, Raynaud, Néron Models, 1990; Bosch, Lütkebohmert, Stable reduction
and uniformization of abelian varieties I, 1985, Prop. 2.2.
-/

open FunctionField IsLocalRing

namespace Curve

variable {K L : Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [IsFunctionField K L]
  {W : ValuationSubring K} {M : Model W L} {c : Branch W L} {x : Place K L}

/-- **A function whose differential generates the dualising sheaf is, up to a constant, the
coordinate of a disc.** Let `a` be regular at a closed point `p`, let `da` have norm one at the
components through `p` and no zero at the places above `p`, and let `x` be such a place. Then `p` is
smooth and the places that specialise to it form a residue disc with coordinate `a - a(x)` and
centre `x`. -/
theorem Model.isResidueDisc_sub {a : L} (hc : c.1 ∈ M.components) (mem : a ∈ M.point c)
    (norm : ∀ b ∈ M.branchesAt (M.point c), b.1.formNorm (diff K a) = 1)
    (order : ∀ Q, M.sp Q = M.point c → Q.ordForm (diff K a) = 0) (sp_eq : M.sp x = M.point c) :
    M.IsResidueDisc c (a - algebraMap K L (x.value a)) x := by
  -- The generator `da` reduces to the differential `ω` of the reduction of `a`.
  classical
  have ha : M.IsDualisingGeneratorAt ∅ (M.point c) (diff K a) :=
    isDualisingGeneratorAt_diff mem norm order (by simp)
  obtain ⟨integral, regular⟩ := c.mem_ring_iff.1 (point_subset_ring c mem)
  let ω := diff (ResidueField W) (c.1.red a)
  have red_eq : c.1.redForm (diff K a) = ω := c.1.redForm_diff integral
  have ne : ω ≠ 0 := red_eq ▸ c.1.redForm_ne_zero_iff.2 (norm c ⟨hc, rfl⟩)
  replace order : c.2.ordForm ω = if M.point c ∈ M.nodes then -1 else 0 := by
    simp [← red_eq, ha.ordForm_redForm hc]
  -- It has no pole, so the point is smooth, and no zero, so `a - a(x)` is a coordinate.
  have no_pole : 0 ≤ c.2.ordForm ω := c.2.ordForm_diff_nonneg regular
  have smooth : M.point c ∉ M.nodes := fun node ↦ by simp [order, node] at no_pole
  exact isResidueDisc_sub_value hc smooth mem sp_eq ne (by simpa [smooth] using order)

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {ρ : B →+* L} {δ : B → B} {θ : Ω[L⁄K]} {ξ : B →+* W}

local notation "ι" => algebraMap W L

omit [IsAlgClosed K] [IsFunctionField K L] in
/-- Regard `f ∈ B` as a function `ρ f` with the value `ξ f` at some point, where the members of `A`
are constant, and let `d ∈ W` be nonzero. If a `W`-algebra `p` contains the difference quotients
`(ρ g - ξ g) / d` of generators `g` of `B` over `A`, then it contains all members of `B` and their
difference quotients. -/
theorem mem_and_differenceQuotient_mem_of_adjoin_eq_top {S : Set B}
    (generates : Algebra.adjoin A S = ⊤)
    (constant : ∀ a, ρ (algebraMap A B a) = ι (ξ (algebraMap A B a)))
    {p : Subalgebra W L} {d : W} (d_ne : (d : K) ≠ 0)
    (mem : ∀ g ∈ S, (d : K)⁻¹ • (ρ g - ι (ξ g)) ∈ p) (f : B) :
    ρ f ∈ p ∧ (d : K)⁻¹ • (ρ f - ι (ξ f)) ∈ p := by
  let t (f : B) := (d : K)⁻¹ • (ρ f - ι (ξ f))
  have regular {f} (hf : t f ∈ p) : ρ f ∈ p := by
    have eq : ρ f = ι (ξ f) + (d : K) • t f := by simp [t, d_ne]
    exact eq ▸ add_mem (algebraMap_mem ..) (p.smul_mem hf d)
  suffices t f ∈ p from ⟨regular this, this⟩
  induction generates.ge (Algebra.mem_top (x := f)) using Algebra.adjoin_induction with
  | mem g hg => exact mem g hg
  | algebraMap a => simp [t, constant]
  | add f g _ _ hf hg => simpa only [t, map_add, add_sub_add_comm, smul_add] using add_mem hf hg
  | mul f g _ _ hf hg =>
    have product_rule : t (f * g) = ρ f * t g + ξ g • t f := by
      simp only [t, map_mul, Algebra.smul_def]
      ring
    exact product_rule ▸ add_mem (mul_mem (regular hf) hg) (p.smul_mem hf _)

/-- **The disc of a vector field.** Let `δ` be a vector field with the dual form `θ` on an algebra
`B` of finite type over `A`. Let each `f ∈ B` have the value `ξ f ∈ W` at a place `x` where `δ` does
not vanish, and let the residue characteristic be zero. Then on some model over `W` there is a
residue disc with centre `x` on which `B` is regular and `δ` has no zero. It has a coordinate `u`
such that `du / θ` has the value one at `x`. -/
theorem IsTangentField.exists_isResidueDisc [Algebra.FiniteType A B] [CharZero (ResidueField W)]
    (h : IsTangentField A ρ δ θ) (value : ∀ f, x ∈ fibre K (ρ f) (ξ f))
    (nonzero : ∃ f, IsUnitIn x.ring (ρ (δ f))) :
    ∃ (M : Model W L) (c : _) (u : L), M.IsResidueDisc c u x ∧
      x ∈ fibre K (formRatio (diff K u) θ) 1 ∧
      ∀ Q, M.sp Q = M.point c → (∀ f, ρ f ∈ Q.ring) ∧ ∃ b, IsUnitIn Q.ring (ρ (δ b)) := by
  -- Take generators of `B`, among them an `f₀` with `(δ f₀)(x) ≠ 0`. Let `δ b` have the largest
  -- value `d`.
  classical
  obtain ⟨f₀, nonzero⟩ := nonzero
  obtain ⟨S, mem₀, generates⟩ : ∃ S : Finset B, f₀ ∈ S ∧ Algebra.adjoin A (S : Set B) = ⊤ :=
    have ⟨S, generates⟩ := Algebra.FiniteType.out (R := A) (A := B)
    ⟨insert f₀ S, by simp, eq_top_mono (Algebra.adjoin_mono (by simp)) generates⟩
  obtain ⟨b, hb, largest⟩ := S.exists_max_image (fun f ↦ W.valuation (ξ (δ f))) ⟨f₀, mem₀⟩
  set d := ξ (δ b)
  have d_ne : (d : K) ≠ 0 := fun zero ↦ by
    have vanishes : ξ (δ f₀) = 0 := by simpa [zero] using largest f₀ mem₀
    simpa [mem_fibre, vanishes, x.isUnitIn_ring_iff.1 nonzero] using value (δ f₀)
  -- The difference quotient `t f` vanishes at `x` and has the differential `s f • θ`. So `t f₀` is
  -- not constant.
  let t (f : B) : L := (d : K)⁻¹ • (ρ f - ι (ξ f))
  let s (f : B) : L := (d : K)⁻¹ • ρ (δ f)
  have vanishes (f) : x.1 (t f) < 1 := (x.valuation_smul_le ..).trans_lt (value f)
  have diff_t (f) : diff K (t f) = s f • θ := by
    simp [t, s, ← h.diff_eq, IsScalarTower.algebraMap_apply W K L]
  have s_eq (f) : s f = algebraMap K L (ξ (δ f) / d) + t (δ f) := by
    simp [s, t, Algebra.smul_def, IsScalarTower.algebraMap_apply W K L, mul_sub, div_eq_inv_mul]
  have s_b : s b = 1 + t (δ b) := by rw [s_eq, div_self d_ne, map_one]
  have nonconstant : Transcendental K (t f₀) := transcendental_of_diff_ne_zero <| by
    simp [diff_t, s, d_ne, nonzero.ne_zero, h.ne_zero]
  -- A member of `A` is a constant function, so it equals its value.
  have constant (a : A) : ρ (algebraMap A B a) = ι (ξ (algebraMap A B a)) := by
    obtain ⟨c, eq⟩ := h.constant a
    obtain rfl : c = ξ (algebraMap A B a) := by
      rw [← x.value_algebraMap c, eq]
      exact fibre.value_eq (value _)
    exact eq.symm
  -- On the model of the `t g` for these `g`, all `f`, all `t f` and the `s g` are regular at the
  -- point under `x`, where `s b` is a unit.
  let M := Model.ofFamily W (fun g : S ↦ t g) ⟨⟨f₀, mem₀⟩, nonconstant⟩
  obtain ⟨c, hc, point_eq⟩ := M.exists_point_eq_sp x
  obtain ⟨mem, regular⟩ : (∀ f, ρ f ∈ M.point c) ∧ ∀ f, t f ∈ M.point c := by
    refine forall_and.1 <| mem_and_differenceQuotient_mem_of_adjoin_eq_top generates constant d_ne
      fun g hg ↦ point_eq.ge ?_
    exact Model.mem_localRing_ofFamily (⟨g, hg⟩ : S)
      (x.mem_of_valuation_lt_one x.compositeRing_le (vanishes g))
  have s_mem (g) (hg : g ∈ S) : s g ∈ M.point c := s_eq g ▸ add_mem
    ((M.point c).algebraMap_mem ⟨_, W.div_mem_of_valuation_le (largest g hg)⟩) (regular _)
  have unit : IsUnitIn (M.point c) (s b) := by
    have small : c.ring.valuation (t (δ b)) < 1 :=
      M.valuation_lt_one_of_sp_eq point_eq.symm (regular _) (vanishes _)
    exact (M.isUnitIn_point_iff (s_mem b hb)).2 (s_b ▸ c.ring.valuation.map_one_add_of_lt small)
  -- So at the places above this point the functions of `B` are regular and `δ b` has no zero.
  have on_disc (Q) (hQ : M.sp Q = M.point c) : (∀ f, ρ f ∈ Q.ring) ∧ IsUnitIn Q.ring (ρ (δ b)) := by
    refine ⟨fun f ↦ M.sp_eq_point_iff.1 hQ (mem f), ?_⟩
    simpa [Q.isUnitIn_ring_iff, s, Q.valuation_smul (inv_ne_zero d_ne)]
      using unit.mono (M.sp_eq_point_iff.1 hQ)
  -- Each component `V` through the point is a Gauss point of some `t f`, where `d(t f) = s f • θ`
  -- has norm one. As `|s f| ≤ 1 = |s b|`, so has `d(t b)`. It has no zero either.
  have norm (a) (ha : a ∈ M.branchesAt (M.point c)) : a.1.formNorm (diff K (t b)) = 1 := by
    obtain ⟨⟨f, hf⟩, gauss⟩ := Model.mem_ofFamily_components.1 ha.1
    set V := a.1
    have through : (M.point c : Set L) ⊆ V.ring := fun _ ↦ M.mem_ring_of_mem_point ha
    refine (V.formNorm_diff_le_one (through (regular b))).antisymm ?_
    grw [← gauss.isSeparating_red.formNorm_diff, diff_t, diff_t, V.formNorm_smul, V.formNorm_smul,
      V.norm_le_one_iff.2 (through (s_mem f hf)), V.norm_eq_one_iff.2 (unit.mono through)]
  have order (Q) (hQ : M.sp Q = M.point c) : Q.ordForm (diff K (t b)) = 0 := by
    simpa [t, Q.ordForm_const_smul, d_ne, IsScalarTower.algebraMap_apply W K L]
      using h.ordForm_diff_eq_zero (on_disc Q hQ).1 (on_disc Q hQ).2
  -- By the first criterion `t b` is a coordinate, up to a constant.
  exact ⟨M, c, _, M.isResidueDisc_sub hc (regular b) norm order point_eq.symm,
    by simpa [mem_fibre, diff_t, formRatio_smul_self h.ne_zero, s_b] using vanishes (δ b),
    fun Q hQ ↦ (on_disc Q hQ).imp_right (⟨b, ·⟩)⟩

end Curve
