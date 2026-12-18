import Lib.StableReduction.Models.Hartogs

/-!
# Lagrange bases on a model

This file constructs good bases of Riemann–Roch spaces on a curve over a valued field. Let `L / K`
be a function field of one variable over an algebraically closed field `K` with a valuation ring
`W`, and `M` a model over `W`. The norm of a function along a component `V` of the special fibre is
its valuation at `V`, and a function is integral if all these norms are at most one.

The space `L(D)` has an integral basis in which the coordinates are the values at general places
(`exists_isLagrangeBasis`). The proof is Gauss–Jordan elimination, with the value at a general place
above a component on which a function is largest as the pivot. Integral functions have integral
values, so such a basis is orthonormal for the largest of the norms
(`IsLagrangeBasis.sections_eq_span`, `IsLagrangeBasis.valuation_coeff_lt_one`), and its reductions
stay independent (`exists_linearIndependent_red`). This bounds `ℓ(D)` by dimensions on the
components, which gives the genus inequality in `Models.Degree`.
Orthonormality also bounds traces (`valuation_finiteRankTrace_lt_one`). The basis itself is used in
`Models.Duality` and for Mumford's formula.

Reference: Bosch–Güntzer–Remmert, Non-Archimedean Analysis, 1984 (orthonormal bases);
Green–Matignon–Pop, On valued function fields I, Manuscripta Math. 1989.
-/

open IsLocalRing Module FunctionField

noncomputable section

/-- **Gauss–Jordan elimination** in a lattice. Let `W` be a valuation ring of `K`, and `Λ` a
`W`-submodule of a finite-dimensional `K`-vector space, on which the linear forms `l a` have their
values in `W`. Suppose that each vector `y ≠ 0` lies in `Λ` after division by some `l a y ≠ 0`. Then
`Λ` contains a basis whose coordinates are among the `l a`. -/
theorem Submodule.exists_basis_coord_eq {K E α : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {W : ValuationSubring K} {Λ : Submodule W E} {l : α → Dual K E}
    (integral : ∀ a, ∀ y ∈ Λ, l a y ∈ W)
    (pivot : ∀ y ≠ 0, ∃ a, l a y ≠ 0 ∧ (l a y)⁻¹ • y ∈ Λ) :
    ∃ (e : Basis (Fin (finrank K E)) K E) (a : _ → α), ∀ i, e i ∈ Λ ∧ e.coord i = l (a i) := by
  -- Add one vector and one form at a time.
  have grow (n) (hn : n ≤ finrank K E) : ∃ (e : Fin n → E) (a : Fin n → α),
      (∀ i, e i ∈ Λ) ∧ ∀ i j, l (a i) (e j) = if i = j then 1 else 0 := by
    induction n with
    | zero => exact ⟨0, nofun, by simp⟩
    | succ n ih =>
    -- The forms vanish at some `y ≠ 0`. Divide it by its pivot, and clear the pivot in the `e j`.
    obtain ⟨e, a, mem, dual⟩ := ih (by omega)
    obtain ⟨y, zero, ne⟩ := (LinearMap.pi (l ∘ a)).ker.ne_bot_iff.1
      (LinearMap.ker_ne_bot_of_finrank_lt (by simpa using! hn))
    replace zero (i) : l (a i) y = 0 := congrFun zero i
    obtain ⟨b, value_ne, z_mem⟩ := pivot y ne
    let z := (l b y)⁻¹ • y
    have cleared (j) : e j - l b (e j) • z ∈ Λ :=
      sub_mem (mem j) (Λ.smul_mem ⟨_, integral b _ (mem j)⟩ z_mem)
    refine ⟨Fin.cons z fun j ↦ e j - l b (e j) • z, Fin.cons b a, Fin.cons z_mem cleared, ?_⟩
    simp [Fin.forall_fin_succ, z, value_ne, zero, dual, (Fin.succ_ne_zero _).symm]
  obtain ⟨e, a, mem, dual⟩ := grow _ le_rfl
  have independent : LinearIndependent K e :=
    .of_pairwise_dual_eq_zero_one e (l ∘ a) (by simp [Pairwise, dual]) (by simp [dual])
  obtain ⟨e, rfl⟩ : ∃ b : Basis _ K E, ⇑b = e :=
    ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank' e independent (by simp)⟩
  exact ⟨e, a, fun i ↦ ⟨mem i, e.ext (by simp [dual, Finsupp.single_apply, eq_comm])⟩⟩

namespace Curve.Model

variable {K L : Type*} [Field K] {W : ValuationSubring K} [Field L] [Algebra K L] {M : Model W L}
  [IsAlgClosed K] [IsFunctionField K L] {ι : Type*} [Fintype ι] {D : Divisor K L}

/-- An integral member of `L(D)` is regular at each closed point above which `D` is zero. -/
theorem mem_sp_of_mem_sections {s : L} (hs : s ∈ M.sections D) {Q : Place K L}
    (off : ∀ P, M.sp P = M.sp Q → D P = 0) : s ∈ M.sp Q := by
  obtain ⟨b, -, eq⟩ := M.exists_point_eq_sp Q
  exact eq.le <| mem_point_iff.2 <|
    (isLocalSection_of_mem_sections hs _).mono fun P hP ↦ (off P (hP.trans eq)).le

omit [IsAlgClosed K] [IsFunctionField K L] in
/-- A combination over the residue field of reductions of integral members of `L(D)` is the
reduction of an integral member: lift the coefficients to `W`. -/
theorem exists_red_eq_sum {e : ι → L} (mem : ∀ i, e i ∈ M.sections D) (c : ι → ResidueField W) :
    ∃ s ∈ M.sections D, ∀ V ∈ M.components, V.red s = ∑ i, c i • V.red (e i) := by
  obtain ⟨w, rfl⟩ := residue_surjective.comp_left c
  exact ⟨∑ i, w i • e i, sum_mem fun i _ ↦ Submodule.smul_mem _ _ (mem i),
    fun V hV ↦ V.red_sum_smul w fun i _ ↦ (mem_sections.1 (mem i)).2 V hV⟩

variable (M) in
/-- The basis `e` of `L(D)` consists of integral functions and solves the interpolation problem at
the places `Q i`. An example is the Lagrange basis of the polynomials of degree less than `n`, for
`n` points of `W` with distinct residues. -/
structure IsLagrangeBasis (e : Basis ι K D.sections) (Q : ι → Place K L) : Prop where
  /-- The members of the basis are integral along all components. -/
  mem_sections (i) : (e i).1 ∈ M.sections D
  /-- The divisor `D` is zero on the formal fibres of the `Q i`. -/
  apply_eq_zero (i P) : M.sp P = M.sp (Q i) → D P = 0
  /-- The coordinates of a function are its values at the `Q i`. -/
  repr_eq (s i) : e.repr s i = (Q i).value s

namespace IsLagrangeBasis

variable {e : Basis ι K D.sections} {Q : ι → Place K L} (he : M.IsLagrangeBasis e Q) {c : ι → K}
include he

/-- Each member of `L(D)` is the combination of a Lagrange basis with its values as coefficients. -/
theorem eq_sum (s : D.sections) : s.1 = ∑ i, (Q i).value s • (e i).1 := by
  simpa [he.repr_eq] using congr(($(e.sum_repr s) : L)).symm

/-- A Lagrange basis spans the integral members of `L(D)` over `W`, since their values are
integral. -/
theorem sections_eq_span : M.sections D = .span W (.range (e · : ι → L)) := by
  refine le_antisymm (fun s hs ↦ ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 he.mem_sections))
  have integral (i) : (Q i).value s ∈ W :=
    value_mem_of_mem_sp (mem_sp_of_mem_sections hs (he.apply_eq_zero i))
  exact (Submodule.mem_span_range_iff_exists_fun W).2
    ⟨fun i ↦ ⟨_, integral i⟩, (he.eq_sum ⟨s, hs.1⟩).symm⟩

/-- If a combination of a Lagrange basis has norm less than one along every component, then all its
coefficients have absolute value less than one. -/
theorem valuation_coeff_lt_one (small : ∀ V ∈ M.components, V.norm (∑ j, c j • (e j).1) < 1) (i) :
    W.valuation (c i) < 1 := by
  -- The coefficient is the value of the combination `s` at `Q i`. Apply the maximum principle.
  let s := ∑ j, c j • e j
  obtain ⟨V, hV, -, le : W.valuation ((Q i).value s) ≤ V.norm s⟩ :=
    M.exists_valuation_value_le fun P hP ↦ by simpa [he.apply_eq_zero i P hP] using! s.2 P
  rw [← he.repr_eq, e.repr_sum_self] at le
  exact le.trans_lt (by simpa only [s, Submodule.coe_sum] using! small V hV)

/-- If a matrix takes each member of a Lagrange basis to a function of norm less than one along all
components, then its trace lies in the maximal ideal of `W`. -/
theorem valuation_trace_lt_one {m : Matrix ι ι K}
    (small : ∀ i, ∀ V ∈ M.components, V.norm (∑ j, m i j • (e j).1) < 1) :
    W.valuation m.trace < 1 :=
  W.valuation.map_sum_lt one_ne_zero fun i _ ↦ he.valuation_coeff_lt_one (small i) i

end IsLagrangeBasis

variable (M D) in
/-- **Lagrange interpolation.** Let places with a property `p` lie above almost all points of each
component. Then `L(D)` has an integral basis in which the coordinates are values at such places. -/
theorem exists_isLagrangeBasis {p : Place K L → Prop}
    (general : ∀ V ∈ M.components, ∀ᶠ P in .cofinite, ∃ Q, M.sp Q = M.point ⟨V, P⟩ ∧ p Q) :
    ∃ (e : Basis (Fin D.ell) K D.sections) (Q : _), M.IsLagrangeBasis e Q ∧ ∀ i, p (Q i) := by
  -- The values at these places are linear forms `l Q` that are integral on the lattice `Λ`.
  let A := {Q // p Q ∧ ∀ P, M.sp P = M.sp Q → D P = 0}
  let l (Q : A) : Dual K D.sections := Q.1.value.domRestrict D.sections
  let Λ := (M.sections D).comap (D.sections.subtype.restrictScalars W)
  have integral (Q : A) (s) (hs : s ∈ Λ) : l Q s ∈ W :=
    (value_mem_of_mem_sp (mem_sp_of_mem_sections hs Q.prop.2) :)
  -- As a pivot for `y` take a general place above the component `V` on which `y` is largest.
  have pivot (y) (ne : y ≠ 0) : ∃ Q, l Q y ≠ 0 ∧ (l Q y)⁻¹ • y ∈ Λ := by
    obtain ⟨V, hV, largest⟩ := M.components.exists_max_image (·.norm y) M.components_nonempty
    obtain ⟨Q, size⟩ : ∃ Q, W.valuation (l Q y) = V.norm y := by
      obtain ⟨P, ⟨Q, hQ, holds⟩, off, size⟩ := ((general V hV).and <|
        (eventually_forall_sp_eq hV D.support.eventually_cofinite_notMem).and
          (eventually_valuation_value_eq hV y)).exists
      exact ⟨⟨Q, holds, by simpa [hQ] using off⟩, (size Q hQ).2⟩
    have scaled (U) (hU : U ∈ M.components) : (l Q y)⁻¹ • y.1 ∈ U.ring :=
      U.inv_smul_mem_ring ((largest U hU).trans size.ge)
    exact ⟨Q, by simpa [← W.valuation.ne_zero_iff, size],
      mem_sections.2 ⟨D.sections.smul_mem _ y.2, scaled⟩⟩
  obtain ⟨e, Q, h⟩ := Λ.exists_basis_coord_eq integral pivot
  choose mem coord using h
  exact ⟨e, (Q ·), ⟨mem, fun i ↦ (Q i).2.2, fun s i ↦ congr($(coord i) s)⟩, fun i ↦ (Q i).2.1⟩

variable (M D) in
/-- **Dimension does not drop under reduction.** The space `L(D)` has `ℓ(D)` integral members whose
reductions, taken on all components at once, are linearly independent over the residue field. -/
theorem exists_linearIndependent_red : ∃ e : Fin D.ell → L, (∀ j, e j ∈ M.sections D) ∧
    LinearIndependent (ResidueField W) fun j (V : M.components) ↦ V.1.red (e j) := by
  -- Take a Lagrange basis. A relation lifts to a combination that is small along every component.
  obtain ⟨e, Q, he, -⟩ := M.exists_isLagrangeBasis D (p := ⊤) (by simp [exists_sp_eq_point])
  refine ⟨(e ·), he.mem_sections, Fintype.linearIndependent_iff.2 fun c relation i ↦ ?_⟩
  obtain ⟨c, rfl⟩ := residue_surjective.comp_left c
  have small (V) (hV : V ∈ M.components) : V.norm (∑ j, c j • (e j).1) < 1 := by
    have mem (j) : (e j).1 ∈ V.ring := (mem_sections.1 (he.mem_sections j)).2 V hV
    have zero : V.red (∑ j, c j • (e j).1) = 0 :=
      (V.red_sum_smul c fun j _ ↦ mem j).trans (by simpa using congrFun relation ⟨V, hV⟩)
    have section_mem : ∑ j, c j • (e j).1 ∈ M.sections D :=
      sum_mem fun j _ ↦ Submodule.smul_mem _ _ (he.mem_sections j)
    exact (V.red_eq_zero_iff_norm_lt_one ((mem_sections.1 section_mem).2 V hV)).1 zero
  exact (W.residue_eq_zero_iff_valuation_lt_one _).2 (he.valuation_coeff_lt_one small i)

/-- **A bound for traces.** Let the linear map `S` have its values in `L(D)`, and let it take each
integral member of `L(D)` to a function of norm less than one along all components. Then its trace
lies in the maximal ideal of `W`. -/
theorem valuation_finiteRankTrace_lt_one {S : End K L} (mem : ∀ φ, S φ ∈ D.sections)
    (small : ∀ φ ∈ M.sections D, ∀ V ∈ M.components, V.norm (S φ) < 1) :
    W.valuation S.finiteRankTrace < 1 := by
  obtain ⟨e, Q, he, -⟩ := M.exists_isLagrangeBasis D (p := ⊤) (by simp [exists_sp_eq_point])
  obtain ⟨m, hm, trace_eq⟩ := LinearMap.exists_matrix_finiteRankTrace_eq e mem
  rw [trace_eq]
  exact he.valuation_trace_lt_one fun i ↦ hm i ▸ small _ (he.mem_sections i)

end Curve.Model
