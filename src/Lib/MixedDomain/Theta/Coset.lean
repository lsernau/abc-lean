import Lib.MixedDomain.Analytic.Holomorphic
import Lib.MixedDomain.Reduction.SmallSpan
import Lib.Hermitian.SpecialPoint.Basic

/-!
# Special subdomains in the fibres of a mixed domain

This file moves the fibres of a special subdomain (a subset of a mixed domain that covers a special
subvariety) into a standard position. The fibre of the domain over a pure point `y` is the
Heisenberg group `V_ℝ × W_ℂ`, whose rational points are called torsion points. The Lie algebra is
`ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, with `𝔢` its pure part and `w` the element that grades it by weight; its elements
are written as quadruples. A special subdomain is given by a rational subalgebra `U`.

Let `B` and `L` be the graded parts of `U` in `V` and `W`. For a point `(y, v, s)` of the subdomain,
a multiple `(y, q v, q² s)` has an integral translate in `B_ℝ × L_ℂ`
(`exists_bounded_dilate_mem_coset`), because `U` contains a rational conjugate of `w` and `q` clears
its denominators. The bound for `q` is a term of a `GrowthScale` `σ`, a sequence in which each term
bounds a power of the one before. Torsion points are dense for holomorphic functions, in `B_ℝ × L_ℂ`
and in each fibre of the subdomain (`IsHolomorphic.eq_zero_of_forall_torsionPoint`). Reduction
theory and the projective models of mixed Shimura varieties use this.

Reference: Gao, *Towards the André–Oort conjecture for mixed Shimura varieties*, 2017, Prop. 7.2;
Gao, *Mixed Ax-Schanuel for the universal abelian varieties*, 2018, Prop. 3.7.
-/

open Matrix Complex Module

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β}

/-! ### Cosets -/

variable (M) in
/-- The point `(y, l, m)` with rational components `l` in `V` and `m` in `W`: a torsion point of the
fibre over `y`. -/
def torsionPoint (y : Fin n → ℝ) (l : α ⊕ α → ℚ) (m : β → ℚ) : M.Point := .mk y ((↑) ∘ l) ((↑) ∘ m)

variable (M) in
/-- The subset `B_ℝ × L_ℂ` of the fibre over `y`, for rational subspaces `B` of `V` and `L` of `W`.
When the bracket maps `B × B` into `L` it is a subgroup of the Heisenberg group `V_ℝ × W_ℂ`, that
is, its own coset through the origin. The fibres of special subdomains are moved into this
position. -/
def coset (B : Submodule ℚ (α ⊕ α → ℚ)) (L : Submodule ℚ (β → ℚ)) (y : Fin n → ℝ) : Set M.Point :=
  {q | q.y = y ∧ q.v ∈ B.realSpan ∧ q.s ∈ L.complexSpan}

variable {p : M.Point} {B : Submodule ℚ (α ⊕ α → ℚ)} {L : Submodule ℚ (β → ℚ)}
  {U : LieSubalgebra ℚ (M.LieAlg ℚ)} {y : Fin n → ℝ} {c : ℝ}

theorem torsionPoint_mem_coset_iff {b c} : M.torsionPoint y b c ∈ M.coset B L y ↔ b ∈ B ∧ c ∈ L :=
  (and_iff_right rfl).trans
    (B.algebraMap_comp_mem_piBaseChange_iff.and L.algebraMap_comp_mem_piBaseChange_iff)

/-- If the bracket maps `B × B` into `L`, then the subset `B_ℝ × L_ℂ` of a fibre is stable under the
integral translations `(4 b, c)` with `b ∈ B` and `c ∈ L`. -/
theorem intTranslation_smul_mem_coset (pairs : Submodule.map₂ (M.pairing ℚ) B B ≤ L) {b c}
    (hb : Int.cast ∘ b ∈ B) (hc : Int.cast ∘ c ∈ L) (hp : p ∈ M.coset B L y) :
    M.intTranslation b c • p ∈ M.coset B L y := by
  obtain ⟨y_eq, v_mem, s_mem⟩ := hp
  -- The translate has the coordinates `4 b + v` and `c + s + ψ(4 b, v) / 2`.
  replace hb : (4 : ℝ) • Int.cast ∘ b ∈ B.realSpan :=
    B.realSpan.smul_mem 4 (B.algebraMap_comp_mem_piBaseChange_iff.2 hb)
  replace hc : Int.cast ∘ c ∈ L.complexSpan := L.algebraMap_comp_mem_piBaseChange_iff.2 hc
  have bracket : ofReal ∘ M.pairing ℝ _ p.v ∈ L.complexSpan :=
    Submodule.ofReal_mem_piBaseChange_iff.2 (pairing_mem_piBaseChange pairs hb v_mem)
  rw [intTranslation_smul]
  exact ⟨y_eq, add_mem hb v_mem, add_mem (add_mem hc s_mem) (Submodule.smul_mem _ _ bracket)⟩

/-- Let the datum have size at most `σ.dim s`. If a subspace of `V` is spanned by integer
vectors with entries at most `σ s`, then the span of its brackets in `W` is spanned by integer
vectors with entries at most `σ (s + 10)`. -/
theorem SizeLE.spanSizeLE_map₂_pairing {σ : GrowthScale} {s : ℕ} (size : M.SizeLE (σ.dim s))
    (hB : B.SpanSizeLE (σ s)) :
    (Submodule.map₂ (M.pairing ℚ) B B).SpanSizeLE (σ (s + 10)) := by
  -- The bracket of two integer vectors `v`, `v'` is the integer vector with entries `vᵀ ψₖ v'`.
  refine hB.map₂ _ fun v v' hv hv' ↦
    ⟨M.pairing ℤ v v', (M.intCast_comp_pairing ℚ v v').symm, fun k ↦ ?_⟩
  -- An entry is a sum of at most `σ.dim s ^ 2` products of three factors, each at most `σ (s + 5)`.
  show (∑ i, v i * ∑ j, M.ψ k i j * v' j).natAbs ≤ σ (s + 10)
  small [size.card_α, size.natAbs_ψ_le]

/-! ### Multiples of points -/

/-- The multiple `(y, c v, c² s)` of `p = (y, v, s)`: multiplication by `c` on the abelian fibre and
by `c²` on the toric fibre, which respects the Heisenberg group law. -/
def Point.dilate (c : ℝ) (p : M.Point) : M.Point := .mk p.y (c • p.v) ((c : ℂ) ^ 2 • p.s)

@[simp] theorem Point.y_dilate : (p.dilate c).y = p.y := rfl

@[simp] theorem Point.v_dilate : (p.dilate c).v = c • p.v := rfl

@[simp] theorem Point.s_dilate : (p.dilate c).s = (c : ℂ) ^ 2 • p.s := rfl

@[simp] theorem Point.dilate_one : p.dilate 1 = p := by
  ext1 <;> simp

/-! ### Special subdomains -/

/-- A vector `a = (t, 0, v, s)` with `t ≠ 0` is `t` times the Deligne grading at the torsion point
`(y, -v / t, -s / (2 t))`. So if a rational subspace `N` contains `a`, then `N_ℂ` contains this
Deligne grading. -/
theorem deligneGrading_torsionPoint_mem {N : Submodule ℚ (M.LieAlg ℚ)} {a} (mem : a ∈ N)
    (ne : a.t ≠ 0) (x_eq : a.x = 0) :
    (M.torsionPoint y (-a.t⁻¹ • a.v) (-(2 * a.t)⁻¹ • a.s)).deligneGrading ∈ N.complexSpan := by
  refine Set.mem_of_eq_of_mem ?_ (N.algebraMap_comp_mem_piBaseChange_iff.2 (N.smul_mem a.t⁻¹ mem))
  ext <;> simp [torsionPoint, ne, x_eq]
  ring

/-- Let the special subdomain of `U` have a point over `y`. Each vector `(t, 0, v, s)` of `U` with
`t ≠ 0` gives a torsion point `(y, -v / t, -s / (2 t))` of the subdomain. -/
theorem torsionPoint_mem_specialSubdomain (hp : p ∈ specialSubdomain U) {a} (mem : a ∈ U)
    (ne : a.t ≠ 0) (x_eq : a.x = 0) :
    M.torsionPoint p.y (-a.t⁻¹ • a.v) (-(2 * a.t)⁻¹ • a.s) ∈ specialSubdomain U :=
  mem_specialSubdomain_of_deligneGrading_mem hp (deligneGrading_torsionPoint_mem mem ne x_eq)

/-- A special subdomain contains a torsion point in every fibre that it meets. -/
theorem exists_torsionPoint_mem_specialSubdomain (hp : p ∈ specialSubdomain U) :
    ∃ l m, M.torsionPoint p.y l m ∈ specialSubdomain U :=
  have ⟨_, _, mem⟩ := exists_conj_weight_mem hp
  ⟨_, _, torsionPoint_mem_specialSubdomain hp mem one_ne_zero rfl⟩

/-- **Torsion points detect zeros.** Let `N` be a rational subspace of the Lie algebra, and consider
the points `(y, v, s)` of one fibre whose Deligne grading `(1, 0, -v, -2 s)` lies in `N_ℂ`. A
holomorphic function that vanishes at the torsion points among them vanishes at all of them. Sets of
this form are `B_ℝ × L_ℂ` and the fibres of a special subdomain (`mem_specialSubdomain_iff`). -/
theorem IsHolomorphic.eq_zero_of_forall_torsionPoint {F} (hF : M.IsHolomorphic F)
    (hp : p ∈ M.domain) {N : Submodule ℚ (M.LieAlg ℚ)} (mem : p.deligneGrading ∈ N.complexSpan)
    (zero : ∀ l m, (M.torsionPoint p.y l m).deligneGrading ∈ N.complexSpan →
      F (M.torsionPoint p.y l m) = 0) : F p = 0 := by
  -- A real vector `a = (t, 0, v, s)` with `t ≠ 0` gives the point with the Deligne grading `a / t`.
  -- Let `G a` be the value of `F` there. It is zero for rational `a` in `N`, and these are dense.
  let N' := N ⊓ LieAlg.x.ker
  let G (a : M.LieAlg ℝ) := F (.mk p.y (-a.t⁻¹ • a.v) (ofReal ∘ (-(2 * a.t)⁻¹ • a.s)))
  have continuous : ContinuousOn G {a | a.t ≠ 0} := hF.continuousOn.comp
    (by unfold Point.mk Point Function.comp; fun_prop (disch := simp)) fun _ _ => hp
  have real {a : M.LieAlg ℝ} (ha : a ∈ N'.realSpan) (ne : a.t ≠ 0) : G a = 0 := by
    have dense : a ∈ closure ({a : M.LieAlg ℝ | a.t ≠ 0} ∩ (Rat.cast ∘ ·) '' N') :=
      (isOpen_ne.preimage (continuous_apply _)).inter_closure ⟨ne, N'.realSpan_subset_closure ha⟩
    refine ((continuous a ne).mono Set.inter_subset_left).eq_const_of_mem_closure dense ?_
    rintro _ ⟨ne, b, ⟨hb, x_eq⟩, rfl⟩
    refine .trans (congrArg F ?_)
      (zero _ _ (deligneGrading_torsionPoint_mem hb (by simpa using ne) x_eq))
    ext <;> simp [torsionPoint]
  -- Along the complex line `re s + t im s` it is entire and zero for real `t`, so zero at `t = i`.
  replace mem : p.deligneGrading ∈ N'.complexSpan := by
    simpa [N', Submodule.mem_piBaseChange_iff_forall_comp_mem] using mem
  obtain ⟨re_mem, im_mem⟩ := Submodule.mem_piBaseChange_iff_re_im_mem_realSpan.1 mem
  let f (t : ℂ) : M.Point := .mk p.y p.v (ofReal ∘ re ∘ p.s + t • ofReal ∘ im ∘ p.s)
  have on_axis (t : ℝ) : F (f t) = 0 := by
    convert real (add_mem re_mem (N'.realSpan.smul_mem t im_mem)) (by simp) using 2
    ext <;> simp [f]
    ring
  have entire : Differentiable ℂ fun t => F (f t) :=
    differentiable_comp_mk hF hp (by fun_prop) fun _ => hp
  have at_I : f I = p := by ext <;> simp [f, mul_comm I]
  exact at_I ▸ congrFun (eq_zero_of_forall_ofReal entire on_axis) I

variable {σ : GrowthScale} {s : ℕ} (hp : p ∈ specialSubdomain U)
include hp

/-- A subalgebra `U` with a nonempty special subdomain contains an integer vector with a bounded
nonzero coefficient `t` of the grading element `w` and with no component in `𝔢`. Precisely, if the
dimensions and structure constants of the datum are at most `σ.dim s`, and `U` is spanned by integer
vectors with entries at most `σ s`, then one can take `|t| ≤ σ (s + 8)`, eight steps further along
the scale `σ`. -/
theorem _root_.Submodule.SpanSizeLE.exists_t_ne_zero (size : M.SizeLE (σ.dim s))
    (hU : U.SpanSizeLE (σ s)) :
    ∃ c : M.LieAlg ℤ, (↑) ∘ c ∈ U ∧ c.t ≠ 0 ∧ c.x = 0 ∧ c.t.natAbs ≤ σ (s + 8) := by
  -- The coefficient of `w` is not zero on some bounded generator of `U ∩ N`, `N = ℚ w ⊕ V ⊕ W`.
  let N := Submodule.pi (.range (.inr ∘ .inl) : Set M.Index) fun _ ↦ (⊥ : Submodule ℚ ℚ)
  have mem_iff {a : M.LieAlg ℚ} : a ∈ N ↔ a.x = 0 := Set.forall_mem_range.trans funext_iff.symm
  have spanned : (U.toSubmodule ⊓ N).SpanSizeLE (σ (s + 8)) :=
    (hU.mono (by small)).inf (Submodule.spanSizeLE_pi_bot _) size.card_index_le
  -- A point of the special subdomain gives a vector of `U ∩ N` with coefficient `1`.
  obtain ⟨v, z, weight_mem⟩ := exists_conj_weight_mem hp
  obtain ⟨_, ⟨⟨mem, mem_N⟩, c, rfl, le⟩, ne⟩ := Submodule.exists_apply_ne_zero_of_mem_span
    (spanned ⟨weight_mem, mem_iff.2 rfl⟩) LieAlg.t one_ne_zero
  exact ⟨c, mem, by simpa using ne, funext fun i =>
    Int.cast_eq_zero.1 (congrFun (mem_iff.1 mem_N) i), le _⟩

/-- **A bounded multiple of a point of a special subdomain has an integral translate in the subgroup
`B_ℝ × L_ℂ` of its fibre.** Here `p = (y, v, z)` lies in the special subdomain of `U`, its multiple
by `q` is `(y, q v, q² z)`, and `B = abelianPart U`, `L = toricPart U`. Let `U` contain an integer
vector `c = (t, 0, c.v, c.s)` with `0 < |t| ≤ σ s`. Then some multiplier `q` with
`1 ≤ q ≤ σ (s + 4)` will do. The proof takes `q = 4 t²`; each term of the sequence `σ`
(`GrowthScale`) is at least the square of the one before. -/
theorem exists_bounded_dilate_mem_coset {c : M.LieAlg ℤ} (mem : (↑) ∘ c ∈ U) (ne : c.t ≠ 0)
    (x_eq : c.x = 0) (t_le : c.t.natAbs ≤ σ s) : ∃ q ∈ Set.Icc 1 (σ (s + 4)), ∃ l m,
      M.intTranslation l m • p.dilate q ∈ M.coset (abelianPart U) (toricPart U) p.y := by
  -- The subdomain contains the torsion point `o = (y, -c.v / t, -c.s / (2 t))`. By the equations of
  -- the slice through `o`, the point `p` is the translate by `o` of a point `x` of `B_ℝ × L_ℂ`.
  have centre := torsionPoint_mem_specialSubdomain hp mem (by simpa) (by simp [x_eq])
  set o := M.torsionPoint p.y _ _ with o_eq
  let x : M.Point := .mk p.y (p.v - o.v) (p.s - o.s - (1 / 2 : ℂ) • ofReal ∘ M.pairing ℝ o.v p.v)
  obtain ⟨-, abelian : x.v ∈ (abelianPart U).realSpan, toric : x.s ∈ (toricPart U).complexSpan⟩ :=
    (mem_specialSubdomain_iff_of_mem centre).1 hp
  -- The multiple of `o` by `q = 4 t²` is the integral point `-(4 t c.v, 8 t³ c.s)`.
  have : NeZero c.t.natAbs := ⟨by simpa using ne⟩
  let q := 4 * c.t.natAbs ^ 2
  have moved : M.intTranslation (c.t • c.v) ((8 * c.t ^ 3) • c.s) • p.dilate q = x.dilate q := by
    ext <;> simp [q, x, o_eq, torsionPoint, intTranslation_smul, Point.translate, pairing_apply,
      dotProduct, mul_assoc, ← Finset.mul_sum] <;> field
  have on_coset : x.dilate q ∈ M.coset (abelianPart U) (toricPart U) p.y :=
    ⟨rfl, Submodule.smul_mem _ _ abelian, Submodule.smul_mem _ _ toric⟩
  exact ⟨q, ⟨NeZero.one_le, by unfold q; small⟩, _, _, moved.symm ▸ on_coset⟩

/-! ### Isogenies -/

omit hp

variable (t : ℕ) (a : M.Aut)

/-- The endomorphism of the mixed datum given by the multiplication `(y, v, s) ↦ (y, t v, t² s)`
followed by the automorphism `a`. It plays the part of multiplication by `t` on an abelian
scheme. -/
def isogeny : M.Hom M :=
  a.toHom.comp <| .blockDiagonal 1 (diagonal fun _ => t) (diagonal fun _ => t ^ 2)
    (by simpa using HermitianDatum.isRealAut_one.toIsMorphism)
    (by simp [mulVec_smul, -mulVec_mulVec]) (by simp [smul_smul, sq])

theorem isogeny_apply (p : M.Point) : isogeny t a p = a • p.dilate t :=
  congrArg (a • ·) (by simp [Hom.blockDiagonal, Point.dilate])

end PolarizedMixedDatum
