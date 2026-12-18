import Lib.Curve.CanonicalNorm.Basic
import Lib.Curve.Determined.Residue
import New.Curves.CanonicalClass.LogTangent
import New.Curves.CanonicalClass.Cover.Volume

/-!
# Local Kodaira–Spencer bounds and nodes under a change of the valued field

This file compares curves with the same equations over different valued fields (`ℂ(t)^alg`, its
reductions modulo `p`, and `ℚ̄`) and shows that local Kodaira–Spencer bounds and nodes change
little. It serves `FunctionField.KappaBound`, `NumberField.KappaBound` and `Main`; heights and
degrees are compared in `NumberField.BelowKappa`.

Let `C` be a curve of genus `g ≥ 2` over `(k, v)`, `k` algebraically closed, mapped to the line by
`x` with finite branch values among `b = (b i)`, and let the `u a` be log tangent vectors at `b`. A
*local Kodaira–Spencer bound*, or *local bound* (`LocalKodairaSpencerBound`), consists of a rank-one
error `δ` of their slopes, a bound `exp β` for their Kodaira–Spencer classes and a further pole
`exp r` at nodes of thickness `≥ mⱼ r`; its *term* is `(2 g - 2) (3 δ + β) + 3 r ∑ 1 / mⱼ`. A *close
Freiman copy*, or *copy*, `C'` over `(k', v')` is given by the formulas of `C` in other constants,
the *partners*, such that small fractions keep their absolute values up to the factor `exp ε`
(`IsCloseFreimanCopy`, with an example). **Main result** (`exists_localKodairaSpencerBound`): for
nonarchimedean `v`, `v'` and `C` of characteristic zero, a local bound for `C` gives one for `C'`
and the partners of the `u a` whose term is larger by `O(ε)`, if `C'` has a stable model. Bounds for
the total thickness of the nodes pass from a copy `C'` of characteristic zero to `C`
(`boundsDepths`). Idea, as in quantifier elimination for valued fields: a few more numbers can be
given partners, so points and forms have copies. Zeros and norms of forms pass to the copies. On a
stable model they decide the size of the value of a form at a point, and so how deep the point lies
above a node.
-/

open Set Size NormedLattice Curve Module IntermediateField
open Real (log exp)

namespace CanonicalClass.BranchedCover

/-! The formulas have size `𝒮 s` (glossary in `Cover.Defs`), the set `G` pairs the constants with
their partners, and `v`, `v'` are compared on fractions of size `𝒮 t`. The hypotheses `room` ask
that `t` exceed `s` by a fixed number. Such shifts, and the factors in errors like `9000 (9 ε)`,
only count steps: each step that adds pairs multiplies `ε` by `9` and lowers `t` by `90`. Closeness
is symmetric (`IsCloseFreimanCopy.symm`), so the two curves may be exchanged.
* `IsCloseFreimanCopy` joins `IsFreimanCopy` (the same formulas) and `IsClose` (nearly the same
  absolute values).
* `SameFraction 𝒮 G s z z'`: the numbers *correspond*, that is, `z` is a fraction of size `𝒮 s` in
  the constants and `z'` the same fraction in their partners.
* `SameFunction G C.xy C'.xy s f f'`: the same for functions, with the coordinates `x`, `y` added.
  A function `φ` stands for the form `φ (dx)ⁿ`.
* `IsPointedPair G s t ξ ξ' Q Q'`: the places `Q` and `Q'` are the only poles of two corresponding
  functions; each is called the *counterpart* of the other. Functions that correspond, over `G` or
  a larger set of pairs, have the same order at `Q` and `Q'`.
* `M.IsStable ∅`: the model `M` is stable, with no marked points.
* `M.IsDeepAt Q D`: the place `Q` has *depth* `D`, that is, `|df / θ| ≤ exp (-D)` for all
  functions `f` regular at the point below `Q` and a local generator `θ` of `ω`. Above a node
  `X Y = c` this says `|X|, |Y| ≤ exp (-D)`, so `2 D` is at most the thickness `-log |c|`. A *deep
  pair* (`IsDeepPair D`) consists of two places of depth `D` above one point.
* `M.BoundsDepths δ`: twice the sum of the depths of places above distinct points of `M` is at
  most `δ`; the total thickness of the nodes is such a number. -/

variable {k K k' K' τ : Type} [Field k] [Field K] [Algebra k K] [Field k']
    [Field K'] [Algebra k' K']
  {N g : ℕ} {C : BranchedCover k K N g} {C' : BranchedCover k' K' N g}
  {s t : ℕ} {ε : ℝ} {G : Set (k × k')} {v : AbsoluteValue k ℝ} {v' : AbsoluteValue k' ℝ}

/-! ### Slopes -/

/-- The slopes `(w i - w j) / (b i - b j)` of paired log tangent vectors `w`, `w'` (velocities of
the `b i`) are values of one fraction of size `𝒮 (s + 3)`. -/
theorem IsFreimanCopy.sameFraction_slope (h : IsFreimanCopy s t G C C') {w w'}
    (hw : ∀ i, (w i, w' i) ∈ G) (q) :
    SameFraction 𝒮 G (s + 3) (slope C.b w q) (slope C'.b w' q) :=
  .div (.sub (.of_mem (hw _)) (.of_mem (hw _)))
    (.sub (.of_mem (h.b_mem _)) (.of_mem (h.b_mem _)))

/-- **Rank-one errors pass to partners.** Let `v`, `v'` be `ε`-close on `G` (`IsClose`), and let the
entries of the matrices `S` and `S'` correspond (`SameFraction`). Then entries and minors have the
same absolute values up to `exp ε`. Call `δ ≥ 0` a rank-one error of `S` if each bound `B ≥ 1` for
the entries bounds the minors of size two by `exp δ * B` (`rankOneErrors`). If `δ` is one for `S`,
then `2 ε + δ` is one for `S'`. -/
theorem _root_.Size.IsClose.add_mem_rankOneErrors (h : IsClose t ε G v v') {κ : Type}
    {S : τ → κ → k} {S' : τ → κ → k'} {δ : ℝ}
    (same : ∀ a q, SameFraction 𝒮 G (s + 3) (S a q) (S' a q)) (hδ : δ ∈ rankOneErrors v S)
    (room : s + 7 ≤ t := by omega) : 2 * ε + δ ∈ rankOneErrors v' S' := by
  -- A bound `B` for the entries passes to `S`, and the bound for the minors passes back.
  refine ⟨by positivity [h.pos, hδ.1], fun B one_le le a a' q q' ↦ ?_⟩
  have le' (a q) : v (S a q) ≤ exp ε * B := by grw [h.abs_le_of_sameFraction (same a q), le]
  have one_le' : 1 ≤ exp ε * B := one_le_mul_of_one_le_of_one_le (Real.one_le_exp h.pos.le) one_le
  calc _ ≤ exp ε * v (S a q * S a' q' - S a q' * S a' q) := h.le <|
          (((same a q).mul (same a' q')).sub ((same a q').mul (same a' q))).of_le (by omega)
    _ ≤ exp ε * (exp δ * (exp ε * B)) := by grw [hδ.2 _ one_le' le']
    _ = exp (2 * ε + δ) * B := by simp [two_mul, Real.exp_add, mul_assoc, mul_left_comm]

namespace IsCloseFreimanCopy

variable {u : τ → Fin (N + 2) → k} {u' : τ → Fin (N + 2) → k'}
  (h : C.IsCloseFreimanCopy C' s t ε G v v') (hu : ∀ a i, (u a i, u' a i) ∈ G)
include h

variable [IsAlgClosed k] [IsFunctionField k K] [IsAlgClosed k'] [IsFunctionField k' K']

/-! ### Residues and integral forms on the copy -/

variable (hv : IsNonarchimedean v) (hv' : IsNonarchimedean v') {n : ℕ} {φ : K} {φ' : K'}

/-- **The Kodaira–Spencer pairing has nearly the same size on the copy.** A velocity vector `w` of
the `b i` pairs with a quadratic differential `φ` by `∑ w i Res_{x = b i} φ dx`. For paired vectors
and corresponding forms the pairing on `C` is at most `exp (9 ε)` times that on `C'`. -/
theorem abs_branchPairing_le {w w'} (hw : ∀ i, (w i, w' i) ∈ G)
    (same : SameFunction G C.xy C'.xy s φ φ') (room : s + 1020 ≤ t := by omega) :
    v (branchPairing C.x C.b w φ) ≤ exp (9 * ε) * v' (branchPairing C'.x C'.b w' φ') := by
  -- Add partners `z'` of the residues `z`. They are the residues on the copy.
  let z (i) := fibreResidue C.x (C.b i) φ
  obtain ⟨H, subset, copy, z', paired⟩ := h.exists_partners z s (by simpa using h.card_branch)
  have partner (i) : SameFraction 𝒮 H (s + 1) (z i) (z' i) := .of_mem (paired i)
  have residue_eq (i) : fibreResidue C'.x (C'.b i) φ' = z' i :=
    copy.fibreResidue_snd_eq_of_sameFraction (.of_mem (copy.b_mem i))
      (same.enlarge subset) (partner i)
  simp only [branchPairing_eq_sum, residue_eq]
  exact copy.abs_le_of_sameFraction <| .sum (by small [h.card_branch]) fun i ↦
    .mul (.of_mem (subset (hw i))) (partner i)

include hv

/-- **Forms have copies of not much larger norm.** Let `v`, `v'` be nonarchimedean, and let `φ` be a
regular form of weight `n ≤ 7` and norm at most `B` on `C`. There is a larger set of pairs `H`,
over which `C'` is still a close copy, at the levels `s + 30` and `t - 90` and with the error `9 ε`,
such that `φ` corresponds to `c φ'` for an integral form `φ'` on `C'` and a constant `c` of size
at most `exp (91 ε) B`. -/
theorem exists_mem_canonicalBall (hn : n ≤ 7) {B : ℝ} (hB : 0 < B)
    (hφ : φ ∈ pluricanonical k C.x n ∧ canonicalNorm v C.x n φ ≤ B)
    (room : s + 870 ≤ t := by omega) :
    ∃ H ⊇ G, C.IsCloseFreimanCopy C' (s + 30) (t - 90) (9 * ε) H v v' ∧
      ∃ c, v' c ≤ exp (91 * ε) * B ∧
      ∃ φ' ∈ canonicalBall (v'.valuationSubring hv') C'.x n,
        SameFunction H C.xy C'.xy (s + 30) φ (c • φ') := by
  -- The coefficient of a regular form is a function of small degree, so it has a copy `ψ`.
  replace hn : n ≤ 𝒮 (s + 5) := hn.trans (by small)
  obtain ⟨H, subset, copy, partner⟩ := h.exists_corresponds (ι := Unit) (𝒮.one_le _)
    fun _ ↦ h.finrank_le_of_mem_pluricanonical hn hφ.1
  obtain ⟨ψ, same⟩ := partner ()
  have regular := copy.mem_pluricanonical same hφ.1
  -- The norm of `ψ` is at most `exp (90 ε) B`.
  have lt : canonicalNorm v' C'.x n ψ < exp (91 * ε) * B := by
    grw [copy.symm.canonicalNorm_le_mul_canonicalNorm hv (by small) regular
      (same.symm.of_le le_self_add), hφ.2]
    gcongr exp ?_ * B
    linarith [h.pos]
  obtain ⟨c, small, φ', integral, rfl⟩ :=
    exists_mem_canonicalBall_smul_eq C'.transcendental hv' h.nontrivial.2 regular lt
  exact ⟨H, subset, copy, c, small.le, φ', integral, same⟩

/-! ### Places on stable models

Write a form of weight `n` as `a θⁿ`, with a local generator `θ` of `ω` on the stable model; its
value on the model at a place `Q` is `a(Q)` (`valueAt`). -/

variable {hv hv'} {M : Model (v.valuationSubring hv) K} {M' : Model (v'.valuationSubring hv') K'}
  (hM : M.IsStable ∅) (hM' : M'.IsStable ∅) {ι : Type}
include hM hM'

section

variable {Q : Place k K} {Q' : Place k' K'}
  (pointed : IsPointedPair G s t C.xy C'.xy Q Q')
include pointed

omit h in
/-- **Zeros pass to the copy**, for forms that are regular at `Q`, as corresponding functions have
the same order at `Q` and `Q'`. -/
theorem valueAt_eq_zero {m : ℕ} (hφ : Q.1 φ ≤ .exp ((n • divForm (diff k C.x)) Q))
    (same : SameFunction G C.xy C'.xy m φ φ') (zero : M.valueAt Q C.x n φ = 0)
    (room : s ≤ m ∧ m + 600 ≤ t := by omega) : M'.valueAt Q' C'.x n φ' = 0 :=
  have vanishes : Q'.1 φ' < .exp ((n • divForm (diff k' C'.x)) Q') := by
    simpa [pointed.valuation_eq same, pointed.ordForm_eq] using
      (hM.isNodal.valueAt_eq_zero_iff C.isBranchSet.diff_ne_zero hφ).1 zero
  (hM'.isNodal.valueAt_eq_zero_iff C'.isBranchSet.diff_ne_zero vanishes.le).2 vanishes

/-- **Values pass to the copy.** Let the form `φ (dx)ⁿ` of weight `n = 6` or `7` have no pole at `Q`
(`hφ`), let `φ'` be its copy, and `Q'` the counterpart of `Q` (`IsPointedPair`). Values are taken
against a local generator of `ωⁿ` on the stable models `M`, `M'` (`Model.valueAt`). Then the value
of `φ'` at `Q'` is at most `exp (91 ε)` times the value of `φ` at `Q`, in absolute value. For
`n ≥ 6` some integral form has the value one at `Q`; `n ≤ 7`, `room` and the factor come from
`exists_mem_canonicalBall`. -/
theorem abs_valueAt_le (hφ : Q.1 φ ≤ .exp ((n • divForm (diff k C.x)) Q)) (hn : n ∈ Icc 6 7)
    (same : SameFunction G C.xy C'.xy (s + 40) φ φ') (room : s + 870 ≤ t := by omega) :
    v' (M'.valueAt Q' C'.x n φ') ≤ exp (91 * ε) * v (M.valueAt Q C.x n φ) := by
  -- Replace `φ` by a regular form with the same value and of norm at most its size; norms and zeros
  -- pass to the copy. Let the value `a` of `φ` be nonzero, and `ψ` an integral form with the value
  -- one. Copy `a ψ`.
  set a := M.valueAt Q C.x n φ
  obtain zero | ne := eq_or_ne a 0
  · simp [zero, valueAt_eq_zero hM hM' pointed hφ same zero]
  obtain ⟨ψ, hψ, one, -⟩ := hM.exists_valueAt_eq C.isBranchSet.diff_ne_zero hn.1 Q Q (one_mem _)
  have regular : a • ψ ∈ pluricanonical k C.x n := Submodule.smul_mem _ a hψ.1
  have norm_le : canonicalNorm v C.x n (a • ψ) ≤ v a := by
    grw [canonicalNorm_smul, ((mem_canonicalBall_iff C.transcendental).1 hψ).2, mul_one]
  obtain ⟨H, subset, copy, c, c_le, ψ', hψ', same_ψ⟩ :=
    h.exists_mem_canonicalBall hv hv' hn.2 (v.pos ne) ⟨regular, norm_le⟩
  -- The difference vanishes at `Q`, so its copy vanishes at `Q'`.
  have value_eq : M'.valueAt Q' C'.x n φ' = c * M'.valueAt Q' C'.x n ψ' := by
    simpa [sub_eq_zero] using valueAt_eq_zero hM hM' (pointed.mono subset copy.toIsPlaneModelPair)
      (Q.1.map_sub_le hφ (regular Q))
      ((same.enlarge subset le_rfl).sub (same_ψ.of_le (by omega))) (by simp [a, one])
  grw [value_eq, map_mul, c_le, hM'.isNodal.abs_valueAt_le_one Q' hψ', mul_one]

/-- **Values of quadratic differentials pass to the copy.** Let the regular form `φ` of weight two
correspond to `φ'`. The value of `φ'` at the counterpart `Q'` of `Q` is at most `exp (91 ε)` times
the value of `φ` at `Q`. Apply `abs_valueAt_le` to the cube, of weight six. -/
theorem abs_valueAt_two_le (hφ : φ ∈ pluricanonical k C.x 2)
    (same : SameFunction G C.xy C'.xy s φ φ') (room : s + 870 ≤ t := by omega) :
    v' (M'.valueAt Q' C'.x 2 φ') ≤ exp (91 * ε) * v (M.valueAt Q C.x 2 φ) := by
  have hφ' : φ' ∈ pluricanonical k' C'.x 2 := h.mem_pluricanonical same hφ
  have cube : v' (M'.valueAt Q' C'.x 2 φ' ^ 3) ≤
      exp (91 * ε) * v (M.valueAt Q C.x 2 φ ^ 3) := by
    rw [← hM.isNodal.valueAt_pow C.isBranchSet.diff_ne_zero (hφ Q),
      ← hM'.isNodal.valueAt_pow C'.isBranchSet.diff_ne_zero (hφ' Q')]
    exact h.abs_valueAt_le hM hM' pointed (pow_mem_pluricanonical hφ 3 Q) (by simp)
      (by corresponds)
  -- Take the cube root; the factor is at most its cube.
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  grw [← map_pow, cube, map_pow, mul_pow, ← Real.exp_nat_mul]
  gcongr exp ?_ * _
  push_cast
  linarith [h.pos]

/-- **Depth passes from the copy to `C`.** If `Q'` has depth at least `D` on the stable model `M'`
of `C'` (`IsDeepAt`; above a node `X Y = c` this is `|X|, |Y| ≤ exp (-D)`), then its counterpart `Q`
(`IsPointedPair`) has depth at least `D - 9000 ε` on `M`. Copying a form costs `91 ε` and comparing
a value, after two enlargements of `G`, costs `91 · 81 ε`; `9000` exceeds the sum `7462`. The gap in
`room` is not sharp. -/
theorem isDeepAt {D} (deep : M'.IsDeepAt Q' D) (room : s + 1110 ≤ t := by omega) :
    M.IsDeepAt Q (D - 9000 * ε) := by
  -- Depth is read on the derivatives at `Q` of the integral forms `φ` that vanish there. Copy `φ`,
  -- then the value `z` of `x` at `Q`.
  have hx := C.isBranchSet.diff_ne_zero
  refine hM.isDeepAt_of_forall hx fun φ hφ zero ↦ ?_
  let z := Q.value C.x
  obtain ⟨G', subset', first, c, c_le : v' c ≤ exp (91 * ε) * 1, φ', hφ',
      same : SameFunction G' C.xy C'.xy (s + 30) φ (c • φ')⟩ :=
    h.exists_mem_canonicalBall hv hv' (by simp) one_pos
      ((mem_canonicalBall_iff C.transcendental).1 hφ)
  -- Each of the two enlargements of `G` multiplies the error by `9`.
  obtain ⟨H, subset, copy : C.IsCloseFreimanCopy C' _ _ (9 * (9 * ε)) H v v', z', paired⟩ :=
    first.exists_partners ![z] (s + 30) (𝒮.one_le _)
  replace same : SameFunction H C.xy C'.xy (s + 60) φ (c • φ') := same.enlarge subset
  replace pointed := pointed.mono (subset'.trans subset) copy.toIsPlaneModelPair
  have zero' : M'.valueAt Q' C'.x 6 (c • φ') = 0 :=
    valueAt_eq_zero hM hM' pointed (hφ.1 Q) same zero
  -- The functions `y = x - z` and `y'` have the same order `e ≠ 0`, a small integer. So the
  -- products `W`, `W'` of the two forms with `dx / (e y)` correspond.
  let y := C.x - algebraMap k K z
  let y' := C'.x - algebraMap k' K' (z' 0)
  have same_y : SameFunction H C.xy C'.xy (s + 60) y y' :=
    sameFunction_fst.sub (.algebraMap (.of_mem (paired 0)))
  have order : Q'.ord y' = Q.ord y := pointed.ord_eq same_y
  have ne : Q.ord y ≠ 0 := Q.ord_sub_value_ne_zero C.transcendental
  let W := φ / (Q.ord y * y)
  let W' := c • φ' / (Q'.ord y' * y')
  have same_W : SameFunction H C.xy C'.xy (s + 71) W W' := by
    -- The order is at most the degree of `x`.
    have : (Q.ord y).natAbs ≤ 𝒮 s := by
      grind [Q.abs_ord_sub_algebraMap_le C.x z, h.finrank_le le_rfl]
    simp only [W, W', order]
    corresponds
  -- Their values are the derivatives. That of `φ'` is small, as `Q'` is deep.
  let d' := Q'.value (M'.localDeriv (M'.sp Q') (M'.localCoeff (M'.sp Q') C'.x 6 φ'))
  have small : v' d' ≤ exp (-D) :=
    deep _ (hM'.isNodal.localCoeff_mem hφ' (M'.exists_point_eq_sp Q'))
  obtain ⟨regular', value'⟩ := hM'.isNodal.valueAt_div_eq_value_localDeriv
    C'.isBranchSet.diff_ne_zero (Submodule.smul_mem _ c hφ'.1 Q') zero' rfl (order.trans_ne ne)
  replace value' : M'.valueAt Q' C'.x 7 W' = c * d' := by
    simpa [d', Model.localCoeff, -Derivation.leibniz] using value'
  calc _ = v (M.valueAt Q C.x 7 W) := by
        rw [(hM.isNodal.valueAt_div_eq_value_localDeriv hx (hφ.1 Q) zero rfl ne).2]
    -- `C` is in turn a close copy of `C'`, so values pass back from `Q'` to `Q`.
    _ ≤ exp (91 * (9 * (9 * ε))) * v' (M'.valueAt Q' C'.x 7 W') :=
        copy.symm.abs_valueAt_le hM' hM pointed.symm regular' (by simp) same_W.symm
    _ ≤ exp (91 * (9 * (9 * ε))) * (exp (91 * ε) * exp (-D)) := by
        grw [value', map_mul, c_le, small, mul_one]
    _ = exp (-(D - 7462 * ε)) := by
        simp only [← Real.exp_add]
        ring_nf
    _ ≤ exp (-(D - 9000 * ε)) := Real.exp_le_exp.2 (by linarith [h.pos])

end

/-- **Points near one node have counterparts above one point.** Let `C'` have characteristic zero,
let the places `Q' i` of `C'` have depth `9000 ε`, and let the places `Q i` of `C` be their
counterparts (`IsPointedPair`). If `Q' i` and `Q' j` lie above one point of the stable model, then
so do `Q i` and `Q j`. For at places of this depth above one point the values of an integral form
differ by at most `exp (-2250 ε)`, which outweighs the errors of the comparison. -/
theorem sp_eq [CharZero k'] {Q : ι → Place k K} {Q' : ι → Place k' K'}
    (pointed : ∀ i, IsPointedPair G s t C.xy C'.xy (Q i) (Q' i))
    (deep : ∀ i, M'.IsDeepAt (Q' i) (9000 * ε)) {i j} (eq : M'.sp (Q' i) = M'.sp (Q' j))
    (room : s + 990 ≤ t := by omega) : M.sp (Q i) = M.sp (Q j) := by
  -- It is enough that no integral form separates the two places of `C`.
  have ε_pos := h.pos
  refine hM.sp_eq_of_abs_valueAt_lt_one C.isBranchSet.diff_ne_zero fun φ hφ zero ↦ ?_
  -- The copy `c φ'` vanishes at one place, so its value at the other is small.
  obtain ⟨H, subset, copy, c, c_le : v' c ≤ exp (91 * ε) * 1, φ', hφ', same⟩ :=
    h.exists_mem_canonicalBall hv hv' (by simp) one_pos
      ((mem_canonicalBall_iff C.transcendental).1 hφ)
  replace same : SameFunction H C.xy C'.xy (s + 70) φ (c • φ') := same.of_le (by omega)
  replace pointed (i) := (pointed i).mono subset copy.toIsPlaneModelPair
  let y' (i) := M'.valueAt (Q' i) C'.x 6 φ'
  have zero' : c * y' j = 0 := by
    simpa using valueAt_eq_zero hM hM' (pointed j) (hφ.1 _) same zero
  have small : v' (y' i - y' j) ≤ exp (-(9000 * ε) / 4) :=
    hM'.isNodal.abs_valueAt_sub_le (by positivity) (deep i) (deep j) eq.symm hφ'
  calc v (M.valueAt (Q i) C.x 6 φ)
    _ ≤ exp (91 * (9 * ε)) * v' (c * (y' i - y' j)) := by
      simpa [mul_sub, zero'] using copy.symm.abs_valueAt_le hM' hM (pointed i).symm
        (Submodule.smul_mem _ c hφ'.1 _) (by simp) same.symm
    _ < 1 := by
      grw [map_mul, c_le, small, mul_one, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
      linarith

/-- **The counterparts of a deep pair are a deep pair**, of a depth less by `9000 ε`, if `C'` has
characteristic zero and the depth is at least `9000 ε`. -/
theorem isDeepPair [CharZero k'] {Q : Bool → Place k K} {Q' : Bool → Place k' K'}
    (pointed : ∀ b, IsPointedPair G s t C.xy C'.xy (Q b) (Q' b)) {D : ℝ}
    (deep : M'.IsDeepPair D Q') (le : 9000 * ε ≤ D) (room : s + 1110 ≤ t := by omega) :
    M.IsDeepPair (D - 9000 * ε) Q where
  isDeepAt b := h.isDeepAt hM hM' (pointed b) (deep.isDeepAt b)
  sp_eq := h.sp_eq hM hM' pointed (fun b ↦ (deep.isDeepAt b).mono le) deep.sp_eq

/-! ### Nodes and local bounds -/

/-- **The total thickness of the nodes of the copy `C'` nearly bounds that of `C`.** The thickness
of a node `X Y = c` is `-log |c|`, and a point above it has depth `D` if `|X|, |Y| ≤ exp (-D)`. Let
`C'` have characteristic zero. If `δ` bounds twice the total depth of places above distinct points
of the stable model of `C'`, then `δ + 𝒮 (s + 800) ε` does so for `C`. -/
theorem boundsDepths (room : s + 1300 ≤ t) [CharZero k'] {δ : ℝ}
    (hδ : M'.BoundsDepths δ) : M.BoundsDepths (δ + 𝒮 (s + 800) * ε) := by
  -- The places `Q i` lie above distinct nodes, so they are few.
  classical
  intro ι _ Q D injective deep
  have card : Fintype.card ι ≤ 𝒮 (s + 10) := by
    have nodes : (univ : Set ι).ncard ≤ M.nodes.ncard := ncard_le_ncard_of_injOn _
      (fun i _ ↦ (deep i).2.mem_nodes hM.isNodal (deep i).1) injective.injOn M.finite_nodes
    have few : M.nodes.ncard ≤ 6 * g := by grind [hM.ncard_nodes_le, C.genus_eq]
    grw [← Nat.card_eq_fintype_card, ← ncard_univ, nodes, few, h.genus_le]
    small
  -- Those of depth above `2 η` have deep counterparts `Q' i`, which lie above distinct points too.
  let η := 9000 * (9 * ε)
  have η_pos : 0 < η := by positivity [h.pos]
  let J := {i // 2 * η < D i}
  obtain ⟨H, -, copy, Q', pointed⟩ := h.exists_isPointedPair (ι := J)
    ((Fintype.card_subtype_le _).trans card) (Q ·) room
  have passes (i : J) : M'.IsDeepAt (Q' i) (D i - η) :=
    copy.symm.isDeepAt hM' hM (pointed i).symm (deep i).2
  have distinct : (M'.sp ∘ Q').Injective := fun i j same ↦ Subtype.ext <| injective <|
    copy.sp_eq hM hM' pointed (fun i ↦ (passes i).mono (by linarith [i.2])) same
  -- So `δ` bounds their depths. The other places count as errors.
  have term_le (i) : 2 * D i ≤ (if 2 * η < D i then 2 * (D i - η) else 0) + 4 * η := by
    split_ifs <;> linarith
  have error : (Fintype.card ι * 40 * 100 * 81 : ℝ) ≤ 𝒮 (s + 800) := by small
  calc ∑ i, 2 * D i ≤ ∑ i : J, 2 * (D i - η) + Fintype.card ι * (4 * η) := by
        grw [term_le, ← Finset.sum_subtype {i | 2 * η < D i} (by simp) fun i ↦ 2 * (D i - η),
          Finset.sum_filter]
        simp [Finset.sum_add_distrib]
    _ ≤ δ + Fintype.card ι * (4 * η) := by
        grw [hδ _ _ distinct fun i ↦ ⟨by linarith [i.2], passes i⟩]
    _ ≤ _ := by linear_combination mul_le_mul_of_nonneg_right error h.pos.le

include hu

/-- **Bounds by values near nodes pass from `C` to the copy `C'`**, with the loss `η = 9000 (9 ε)`.
Let `C` have characteristic zero, and let the `u' a` be partners of the `u a` (`hu`). A *deep pair*
consists of two places of a given depth above one point of the stable model (`IsDeepPair`). Suppose
there are at most `6 g` pairs `Q j`, deep of depth `D j` if `D j > 0`, such that for each `a` and
each integral quadratic differential `ψ` the pairing of `u a` with `ψ` (`branchPairing`) is at most
`exp β`, or at most `exp A |ψ (Q)|` for a member `Q` of some pair (`BoundedByDeepPairs`; in a local
bound `A = β + r`). Then the same holds for the `u' a` on `C'`, with `β + η`, `A + η` and the depths
`D j - η`. The loss is that of `isDeepAt` after one enlargement of `G`; `room` is not sharp. -/
theorem boundedByDeepPairs [CharZero k] (room : s + 1300 ≤ t) [Fintype ι]
    (few : Fintype.card ι ≤ 6 * g) {β A : ℝ} {D : ι → ℝ}
    (cover : M.BoundedByDeepPairs C.x (branchPairing C.x C.b ∘ u) β A D) :
    let η := 9000 * (9 * ε)
    M'.BoundedByDeepPairs C'.x (branchPairing C'.x C'.b ∘ u') (β + η) (A + η) (D · - η) := by
  -- The places `Q` have counterparts `Q'` over a larger set of pairs `G'`. From here on read `C` as
  -- a copy of `C'`.
  intro η
  obtain ⟨Q, pairs, bound⟩ := cover
  replace few : Fintype.card ι ≤ 𝒮 (s + 6) := few.trans (by small [h.genus_le])
  obtain ⟨G', subset', near : C.IsCloseFreimanCopy C' (s + 30) (t - 90) (9 * ε) G' v v', Q',
      pointed⟩ :=
    h.exists_isPointedPair (by small [few, Fintype.card_bool.le]) Q.uncurry room
  have ε_pos : 0 < ε := h.pos
  have pairs' (j) (pos : 0 < D j - η) : M'.IsDeepPair (D j - η) (Q'.curry j) :=
    near.symm.isDeepPair hM' hM (fun b ↦ (pointed (j, b)).symm) (pairs j (by linarith))
      (sub_pos.1 pos).le
  refine ⟨Q'.curry, pairs', fun i ψ' hψ' ↦ ?_⟩
  -- Over a still larger set `H`, with the error `ε'`, an integral form `ψ'` corresponds to `c ψ`
  -- for an integral `ψ`. The pairings have about the same size.
  let ε' := 9 * (9 * ε)
  obtain ⟨H, subset, copy : C'.IsCloseFreimanCopy C (s + 60) (t - 90 - 90) ε' H v' v,
      c, c_le : v c ≤ exp (91 * (9 * ε)) * 1,
      ψ, hψ, same : SameFunction H C'.xy C.xy (s + 60) ψ' (c • ψ)⟩ :=
    near.symm.exists_mem_canonicalBall hv' hv (by simp) one_pos
      ((mem_canonicalBall_iff C'.transcendental).1 hψ')
  have pairing_le : v' ((branchPairing C'.x C'.b ∘ u') i ψ') ≤
      exp (9 * ε') * (v c * v ((branchPairing C.x C.b ∘ u) i ψ)) := by
    simpa using copy.abs_branchPairing_le (fun j ↦ subset (subset' (hu i j))) same
  obtain small | ⟨j, b, le⟩ := bound i ψ hψ
  · -- The pairing on `C` is at most `exp β`, and the losses `9 ε' + 91 (9 ε)` stay below `η`.
    left
    grw [pairing_le, c_le, small, mul_one, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · -- It is at most `exp A` times the value `y` of `ψ` at a place of a pair. The value `c y` of
    -- `c ψ` is bounded by that of `ψ'` at the counterpart.
    set y := M.valueAt (Q j b) C.x 2 ψ
    let y' := M'.valueAt (Q' (j, b)) C'.x 2 ψ'
    have value_le : v c * v y ≤ exp (91 * ε') * v' y' := by
      simpa using copy.abs_valueAt_two_le hM' hM
        ((pointed (j, b)).symm.mono subset copy.toIsPlaneModelPair) hψ'.1 same
    refine .inr ⟨j, b, ?_⟩
    calc _ ≤ exp (9 * ε') * (exp A * (exp (91 * ε') * v' y')) := by
          grw [pairing_le, le, mul_left_comm (v c), value_le]
      _ ≤ exp (A + η) * v' y' := by
          simp only [← mul_assoc, ← Real.exp_add, ε', η]
          gcongr exp ?_ * _
          linarith

omit hv hM in
/-- **Local bounds pass from `C` to the copy `C'`.** A local bound at a nonarchimedean absolute
value measures the poles of the Kodaira–Spencer classes of log tangent vectors `u a` at the
`b i`, and gives the term of that place in the upper bound for `κ = ω²`
(`LocalKodairaSpencerBound`). Let `C` and `C'` be given by the same formulas of size `𝒮 s`, with
absolute values that agree up to `exp ε`. Let `C'` have a stable model `M'`, and let `C` have
characteristic zero. A local bound `B` on `C` for the `u a` gives a local bound on `C'` for their
partners `u' a` (`hu`). Its pole `r` at the nodes is at most that of `B`, and its term is at most
that of `B` plus `𝒮 (s + 30) ε`, a multiple of `ε` that depends only on the size of the formulas. -/
theorem exists_localKodairaSpencerBound [CharZero k] (B : C.LocalKodairaSpencerBound u v)
    (room : s + 1300 ≤ t := by omega) :
    ∃ B' : C'.LocalKodairaSpencerBound u' v', B'.r ≤ B.r ∧ B'.term ≤ B.term + 𝒮 (s + 30) * ε := by
  -- The bounds by deep pairs pass to `C'` with the loss `η`.
  have ε_pos := h.pos
  let η := 9000 * (9 * ε)
  have bounded : M'.BoundedByDeepPairs C'.x (branchPairing C'.x C'.b ∘ u') (B.β + η)
      (B.β + B.r + η) (B.m · * B.r / 2 - η) :=
    h.boundedByDeepPairs hu B.stable hM' room B.few B.bounded
  -- Lower the pole `r` by `2 η`, but not below zero, and raise `β` by `3 η`. As `m j ≥ 1`, this
  -- lowers the depths `m j * r / 2` by at least `η`.
  let r := max 0 (B.r - 2 * η)
  have r_le : r ≤ B.r := max_le B.r_nonneg (sub_le_self _ (by positivity))
  have pole_le : B.β + B.r + η ≤ B.β + 3 * η + r := by linarith [le_max_right 0 (B.r - 2 * η)]
  have depth_le (j) (pos : 0 < B.m j * r / 2) : B.m j * r / 2 ≤ B.m j * B.r / 2 - η := by
    obtain eq | eq : r = 0 ∨ r = B.r - 2 * η := max_choice ..
    · simp [eq] at pos
    · linear_combination B.m j / 2 * eq + η * B.one_le j
  let B' : C'.LocalKodairaSpencerBound u' v' :=
    { δ := 2 * ε + B.δ, β := B.β + 3 * η, r, J := B.J, m := B.m, nonarch := hv', M := M'
      stable := hM'
      rank_one := h.add_mem_rankOneErrors (fun a ↦ h.sameFraction_slope (hu a)) B.rank_one
      β_nonneg := by positivity [B.β_nonneg]
      r_nonneg := le_max_left ..
      one_le := B.one_le
      few := B.few
      bounded := bounded.mono (by linarith) pole_le depth_le }
  refine ⟨B', r_le, ?_⟩
  -- The errors in `δ` and `β` cost `χ (6 ε + 3 η)`, a small multiple of `ε`.
  set χ : ℝ := 2 * g - 2
  have factor : χ * (6 + 3 * (9000 * 9)) ≤ 𝒮 (s + 30) := by
    grw [show χ ≤ 2 * g from sub_le_self _ zero_le_two]
    small [h.genus_le]
  calc χ * (3 * (2 * ε + B.δ) + (B.β + 3 * η)) + 3 * r * ∑ j, 1 / B.m j
    _ ≤ χ * (3 * (2 * ε + B.δ) + (B.β + 3 * η)) + 3 * B.r * ∑ j, 1 / B.m j := by
      grw [r_le]
      exact B.sum_one_div_nonneg
    _ = B.term + χ * (6 + 3 * (9000 * 9)) * ε := by
      rw [LocalKodairaSpencerBound.term]
      ring
    _ ≤ B.term + 𝒮 (s + 30) * ε := by grw [factor]

end IsCloseFreimanCopy

end CanonicalClass.BranchedCover
