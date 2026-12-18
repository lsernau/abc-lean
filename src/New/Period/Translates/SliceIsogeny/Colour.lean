import New.Period.Translates.Defs
import Lib.Hermitian.Adele.StrongApproximation
import Lib.LinearAlgebra.Subspace.Hyperplanes
import Lib.LinearAlgebra.Subspace.Tensor

/-!
# Colours for tuples

This file holds the algebra of the determinant method on powers (`DeterminantOnPowers`) and the
facts modulo a prime `r` that feed it (`NearlyCommutes`). Let a group `G` act on `R = 𝔽_r ^ A`, for
a finite set `A`, with a subspace `W`. Attach to each `g ∈ G` a space `S g` of vectors over a field;
in use it holds the conditions for forms to vanish on the translate by `g` of a set of points. A
tuple `h ∈ G ^ κ` maps `W` to `R ^ κ` by `w ↦ (h c • w)_c`, and its *colours* are the linear forms
that vanish on the graph. So a tuple has many colours, and colours do not partition the tuples. For
each colour add up the tensor products of the `S (h c)` over the tuples with this colour
(`colourSpace`).

Example. Let `G = SL₂(ℤ)` act on `R = 𝔰𝔩₂(𝔽_r)` by conjugation, `r` odd, with `W` the line of
`m = diag(1, -1)` and tuples of length one. A colour is a condition `φ (g m g⁻¹) = c` with a linear
form `φ` and `c ∈ 𝔽_r`, and each `g` has the share `1 / r` of all colours. If `S g` depends only on
`g m g⁻¹`, each such space occurs for this share only. If it depends only on the coset
`g H` of the upper unipotent group `H`, the coset shows `r` conjugates, and at least half of the
colours hold for one of them. Comparing the two sums bounds `r`.

Main results: if `S g` is bounded in terms of the vector `g w`, for one `w ≠ 0` in `W`, the mean
dimension of these sums is at most `1 / r` of a total (`mul_sum_finrank_colourSpace_le`), as one
vector lies on few hyperplanes. Let `S g` depend only on the coset of a subgroup with `N` elements
that fix no vector of `W` but zero and whose `r`-th powers act trivially. Then for tuples of length
`N |A|` the mean is at least half the dimension of the sum over all tuples
(`card_mul_pow_le_sum_finrank_colourSpace`), as
each coset gives many graphs that meet in zero and at least half of the forms kill one of them
(`Lib.LinearAlgebra.Subspace.Hyperplanes`).

In the second part `𝔛` is the hermitian domain of a Lie algebra over `ℤ` of rank `n`, `V` a
rational subalgebra normalised by a point `p`, and `𝔛 ∩ (p + V_ℝ)` its *slice*, a weakly special
subdomain. Let `V` be the least rational subspace whose real span contains the differences of points
of the slice. By strong approximation the integral automorphisms that keep the slice have the
residues of the integral members of the elementary group of `V ⊗ ℚ_r`
(`IsSliceDirection.exists_map_eq_map_toZMod`).
-/

open ConjAct Matrix GeneralLinearGroup Module Set Submodule PadicInt
open scoped Pointwise

variable {n r : ℕ} [prime : Fact r.Prime]

/-! ### Colours -/

section

variable {G A α K : Type} [Group G] [Field K] (ρ : G →* End (ZMod r) (A → ZMod r))
  (W : Submodule (ZMod r) (A → ZMod r)) (κ : Type) [Fintype κ] (S : G → Submodule K (α → K))

/-- The *colours* for tuples with index set `κ`: the linear forms on `R ^ κ × W`, where
`R = 𝔽_r ^ A`. Such a form is a pair of forms `φ` on `R ^ κ` and `λ` on `W`; for given `φ`, each
linear map `W → R ^ κ` has exactly one `λ` for which the form vanishes on its graph. -/
abbrev Submodule.Colour : Type := Dual (ZMod r) ((κ → A → ZMod r) × W)

/-- There are finitely many colours. -/
noncomputable instance [Finite A] : Fintype (W.Colour κ) :=
  have := Module.finite_of_finite (ZMod r) (M := W.Colour κ)
  .ofFinite _

variable {W κ} in
/-- Let `G` act on `R` by `ρ`. The tuple `h` *has the colour* `f` if `f` vanishes on the graph of
the map `w ↦ (h c • w)_c` on `W`. This is the sum of the tensor products of the spaces `S (h c)`
over the tuples `h` with the colour `f`. For `W = 0` each tuple has each colour, and it is the
tensor power of the sum of all `S g`. -/
def MonoidHom.colourSpace (f : W.Colour κ) : Submodule K ((κ → α) → K) :=
  ⨆ (h : κ → G) (_ : ∀ w : W, f (fun c ↦ ρ (h c) w, w) = 0), tensor fun c ↦ S (h c)

variable {ρ W κ S} [Finite α] [Fintype A]

/-- **One vector allows few colours.** Let `w ≠ 0` lie in `W`, and let `S g` lie in a space
`U (g w)` that depends only on the vector `g w`. Then the mean dimension of the sums for the colours
is at most `u ^ #κ / r`, where `u` is the sum of the dimensions of the `U v`. -/
theorem MonoidHom.mul_sum_finrank_colourSpace_le [DecidableEq A] {w} (mem : w ∈ W) (ne : w ≠ 0)
    {U : (A → ZMod r) → Submodule K (α → K)} (le : ∀ g, S g ≤ U (ρ g w)) :
    r * ∑ f : W.Colour κ, finrank K (ρ.colourSpace S f) ≤
      Nat.card (W.Colour κ) * (∑ v, finrank K (U v)) ^ Fintype.card κ := by
  -- Count the pairs of a colour `f` and a family `v` of vectors with `f (v, w) = 0`, each with the
  -- weight `∏ c, dim U (v c)`, first by `f` and then by `v`.
  classical
  let zeros (v : κ → A → ZMod r) : Finset (W.Colour κ) := {f | f (v, ⟨w, mem⟩) = 0}
  let weight (v : κ → A → ZMod r) := ∏ c, finrank K (U (v c))
  -- A tuple `h` of the colour `f` takes `w` to such a family, `v c = h c • w`.
  have space_le (f) : ρ.colourSpace S f ≤
      ⨆ v ∈ Finset.univ.filter (f ∈ zeros ·), tensor fun c ↦ U (v c) :=
    iSup₂_le fun h colour ↦ le_iSup₂_of_le (fun c ↦ ρ (h c) w)
      (by simpa [zeros] using colour ⟨w, mem⟩) (tensor_mono fun c ↦ le (h c))
  have finrank_le (f) : finrank K (ρ.colourSpace S f) ≤ ∑ v with f ∈ zeros v, weight v :=
    (Submodule.finrank_mono (space_le f)).trans (finrank_biSup_tensor_le ..)
  -- A given `(v, w) ≠ 0` is a zero of one in `r` of the forms.
  have card_zeros (v) : r * (zeros v).card = Nat.card (W.Colour κ) := by
    simpa [zeros, Fintype.card_subtype] using card_mul_card_apply_eq_zero (K := ZMod r)
      (v := ((v, ⟨w, mem⟩) : _ × W)) (by simp [ne])
  calc _ ≤ r * ∑ f, ∑ v with f ∈ zeros v, weight v := by grw [finrank_le]
    _ = r * ∑ v, ∑ _f ∈ zeros v, weight v := by
      rw [Finset.sum_comm' (t' := .univ) (s' := zeros) (by simp)]
    _ = ∑ v, r * (zeros v).card * weight v := by simp [Finset.mul_sum, mul_assoc]
    _ = Nat.card (W.Colour κ) * ∏ _ : κ, ∑ v, finrank K (U v) := by
      simp only [card_zeros, ← Finset.mul_sum, Fintype.prod_sum, weight]
    _ = _ := by simp

/-- **A subgroup without fixed vectors gives half of the total.** Let elements `γ t` of a subgroup
`H`, whose `r`-th powers act trivially, fix no vector but zero in `W`. Index the tuples by the pairs
of a `t` and a coordinate in `A`. Let `S₀ g ≤ S (g h)` for all `h ∈ H`. Then the mean over the
colours of the dimension of `colourSpace S` is at least half the dimension of
the tensor power of the sum of all `S₀ g`. -/
theorem MonoidHom.card_mul_pow_le_sum_finrank_colourSpace {θ : Type} [Fintype θ] {H : Subgroup G}
    {γ : θ → G} (mem : ∀ t, γ t ∈ H) (order : ∀ t, ρ (γ t) ^ r = 1)
    (free : ∀ w ∈ W, (∀ t, ρ (γ t) w = w) → w = 0) {S₀ : G → Submodule K (α → K)}
    (le : ∀ g, ∀ h ∈ H, S₀ g ≤ S (g * h)) :
    Nat.card (W.Colour (θ × A)) * finrank K ↥(⨆ g, S₀ g) ^ Fintype.card (θ × A) ≤
      2 * ∑ f : W.Colour (θ × A), finrank K (ρ.colourSpace S f) := by
  -- The power is spanned by the products for the tuples `h`. It suffices that each vector `v` of
  -- such a product lies in half of the sums.
  classical
  have total : finrank K ↥(⨆ g, S₀ g) ^ Fintype.card (θ × A) ≤
      finrank K ↥(⨆ h : θ × A → G, tensor fun c ↦ S₀ (h c)) :=
    ((finrank_tensor fun _ ↦ ⨆ g, S₀ g).trans (Finset.prod_const _)).ge.trans
      (Submodule.finrank_mono (tensor_iSup_le fun _ ↦ S₀))
  grw [total, iSup_eq_span]
  refine card_mul_finrank_span_le fun v hv ↦ ?_
  obtain ⟨h, hv⟩ := mem_iUnion.1 hv
  -- A vector `p ∈ W` with the coordinates `p i` gives the tuple `g p` of the `h c * γ t ^ p i`. Its
  -- graph is the image of `T p`.
  let g (p : W) (c : θ × A) := h c * γ c.1 ^ (p.1 c.2).val
  let T (p) : W →ₗ[ZMod r] _ × W := .prod (.pi fun c ↦ ρ (g p c) ∘ₗ W.subtype) .id
  -- Two graphs meet in zero: some `γ t` moves `w ≠ 0`, with the period `r`, so its powers tell `p`.
  have apart (p p' w w') (eq : T p w = T p' w') : w = w' ∧ (p = p' ∨ w = 0) := by
    obtain rfl : w = w' := congr($eq.2)
    refine ⟨rfl, or_iff_not_imp_right.2 fun ne ↦
      Subtype.ext (funext fun i ↦ ZMod.val_injective r ?_)⟩
    obtain ⟨t, moved⟩ := not_forall.1 (mt (free _ w.2) (by simpa))
    have periodic : (ρ (γ t))^[r] w = w := by simp [← pow_apply_eq_iterate, order]
    have period := Function.minimalPeriod_eq_prime periodic moved
    have cancel : (ρ (γ t))^[(p.1 i).val] w = (ρ (γ t))^[(p'.1 i).val] w :=
      (Representation.apply_bijective ρ (h (t, i))).1 <| by
        simpa [T, g, pow_apply_eq_iterate] using congr($eq.1 (t, i))
    exact Function.iterate_injOn_Iio_minimalPeriod ((ZMod.val_lt _).trans_eq period.symm)
      ((ZMod.val_lt _).trans_eq period.symm) cancel
  -- So half of the forms vanish on one of the graphs, and are a colour of that tuple.
  refine (card_dual_le_two_mul apart).trans <| Nat.mul_le_mul_left 2 <|
    Nat.card_mono (toFinite _) fun f ⟨p, kills⟩ ↦ ?_
  have moved : v ∈ tensor fun c ↦ S (g p c) := tensor_mono (fun c ↦ le _ _ (pow_mem (mem _) _)) hv
  exact mem_iSup_of_mem (g p) (mem_iSup_of_mem (fun w ↦ congr($kills w)) moved)

end

/-! ### Residues -/

/-- A matrix in the congruence subgroup of level `r` is `1` modulo `r`. -/
theorem Matrix.GeneralLinearGroup.map_toZMod_eq_one {a : GL (Fin n) ℤ_[r]}
    (level : a.map (algebraMap _ ℚ_[r]) ∈ padicCongruenceSubgroup r r) :
    a.map toZMod = 1 := by
  ext i j
  simpa [sub_eq_zero, Matrix.one_apply, apply_ite toZMod] using
    map_dvd toZMod (map_mem_padicCongruenceSubgroup_iff_dvd.1 level i j)

attribute [local simp] Matrix.GeneralLinearGroup.map_map_intCast

/-- Conjugation by `k ≡ 1` modulo `r` takes an integral matrix `m` to an integral matrix with the
residue of `m`. -/
theorem Matrix.GeneralLinearGroup.exists_map_toZMod_eq {k : GL (Fin n) ℚ_[r]}
    (hk : k ∈ padicCongruenceSubgroup r r) (m : Matrix (Fin n) (Fin n) ℤ_[r]) :
    ∃ B : Matrix _ _ ℤ_[r], B.map (algebraMap _ ℚ_[r]) = toConjAct k • m.map (algebraMap _ ℚ_[r]) ∧
      B.map toZMod = m.map toZMod := by
  -- The matrix `k` is an integral matrix `c` with the residue `1`. Take `B = c m c⁻¹`.
  obtain ⟨c, rfl⟩ := isBoundedWithInverse_one_iff_exists_map.1 hk.1
  have residue : c.map toZMod = 1 := map_toZMod_eq_one hk
  refine ⟨c * m * c⁻¹.1, ?_, ?_⟩
  · -- Conjugation commutes with the inclusion into `ℚ_r`.
    simp [units_smul_def, ← map_inv, -coe_units_inv]
  · -- The residue of `B` is `1 * m * 1⁻¹`.
    simp [← val_map_apply, residue, -coe_units_inv]

namespace HermitianDatum

variable {D : HermitianDatum n} {V : Submodule ℚ (Fin n → ℚ)}
  {𝒪 : Set (Matrix (Fin n) (Fin n) ℚ_[r])} {k : ℕ}

open FiniteAdele in
/-- **Strong approximation modulo `r`.** Let `V` be a rational subalgebra normalised by `p`, and the
least rational subspace whose real span contains the differences of points of the slice
`𝔛 ∩ (p + V_ℝ)` (`IsSliceDirection`). Let
`u ∈ GL_n(ℤ_r)` be a product of exponentials of nilpotent elements of `V ⊗ ℚ_r`. Then some integral
automorphism maps the slice onto itself and has the residue of `u` modulo `r`. -/
theorem IsSliceDirection.exists_map_eq_map_toZMod {p} (hV : D.IsSliceDirection V p)
    {u : GL (Fin n) ℤ_[r]}
    (mem : u.map (algebraMap _ ℚ_[r]) ∈ D.elementaryGroup (V.piBaseChange _)) :
    ∃ γ ∈ MulAction.stabilizer D.aut (D.slice V p), u.map toZMod = γ.1.map (Int.castRingHom _) := by
  -- Let `x` be `u`, placed at `r`. A rational map `β` that keeps the slice is `≡ x` modulo `r`.
  let x : GL (Fin n) FiniteAdele := placeAt r (u.map (algebraMap _ ℚ_[r]))
  obtain ⟨_, ⟨β, ⟨rational, keeps⟩, rfl⟩,
      near : x⁻¹ * β.toAdelic ∈ FiniteAdele.congruenceSubgroup _ r⟩ :=
    FiniteAdele.mem_closure_iff.1 (hV.strong_approximation mem) r prime.out.pos
  -- Both `x` and `x⁻¹ β` are integral (of level `1`), so `β` is an integral automorphism `γ`.
  have x_integral : x ∈ FiniteAdele.congruenceSubgroup _ 1 := placeAt_mem_congruenceSubgroup
    (map_mem_padicCongruenceSubgroup_iff_dvd.2 fun i j ↦ by simp)
  have β_integral : β.toAdelic ∈ FiniteAdele.congruenceSubgroup _ 1 :=
    (mul_mem_cancel_left (inv_mem x_integral)).1
      (FiniteAdele.congruenceSubgroup_anti (one_dvd r) near)
  obtain ⟨γ, rfl : γ.toRat = β⟩ := exists_map_intCast_eq β_integral
  have aut : γ ∈ D.aut := toRat_mem_rationalGroup_iff.1 rational
  refine ⟨⟨γ, aut⟩, (toRat_smul_set ..).symm.trans keeps, ?_⟩
  -- The component of `x⁻¹ γ` at `r` is `u⁻¹ γ`, which is therefore `1` modulo `r`.
  let quotient : GL (Fin n) ℤ_[r] := u⁻¹ * γ.map (Int.castRingHom _)
  have level : quotient.map (algebraMap _ ℚ_[r]) ∈ padicCongruenceSubgroup r r := by
    simpa [quotient, x] using! mem_congruenceSubgroup_iff_localPart.1 near r
  simpa [quotient, inv_mul_eq_one] using map_toZMod_eq_one level

/-- Let the rational automorphism `a` lie in `GL_n(ℤ_r)`. Let `a⁻¹ V` be far from commuting with a
set `𝒪` of `r`-adic matrices: modulo `r` its group lies in the centraliser of no integral member of
`𝒪`, by witnesses of size at most `k` that serve all members (`IsFarFromCommuting`; hypotheses of
this kind are named `moves`). Then `V` is far from commuting with `a 𝒪 a⁻¹`, with the same `k`. -/
theorem IsFarFromCommuting.conj {a} (aut : a ∈ D.rationalGroup)
    (integral : (padicAbs r).IsBoundedWithInverse 1 (toPadic r a))
    (moves : D.IsFarFromCommuting (V.comap a.1.mulVecLin) 𝒪 k) :
    D.IsFarFromCommuting V (toConjAct (toPadic r a) • 𝒪) k := by
  -- Let `b` be `a` over `ℤ_r`, with the residue `b₀`. Keep `W`, take `g' t = b (g t) b⁻¹` for the
  -- `g t`, and let `h` act as `b₀⁻¹ h b₀` did.
  obtain ⟨θ, A, _, _, ρ, W, g, card, elementary, free, marks⟩ := moves
  obtain ⟨b, eq : b.map _ = toPadic r a⟩ :=
    isBoundedWithInverse_one_iff_exists_map.1 integral
  let b₀ := b.map toZMod
  let g' (t) := b * g t * b⁻¹
  -- Conjugation by `a` takes the elementary group of `a⁻¹ V` to that of `V`.
  have inner (t) : (g' t).map (algebraMap _ ℚ_[r]) ∈ D.elementaryGroup (V.piBaseChange _) := by
    simpa [g', eq] using! D.conj_mem_elementaryGroup
      ((rationalGroup_le_autGroup aut).map (Rat.castHom ℚ_[r]))
      (fun _ ↦ mem_piBaseChange_comap_iff.1) (elementary t).1
  refine ⟨θ, A, _, _, ρ.comp (MulAut.conj b₀).symm, W, g', card, fun t ↦ ⟨inner t, ?_⟩, ?_,
    fun m hm ↦ ?_⟩
  · -- The residue of `g' t` is conjugate to that of `g t`, so has the `r`-th power `1`.
    simp [g', (elementary t).2]
  · -- It acts as that of `g t` did, so the `g' t` fix no vector of `W` but zero.
    simpa [g', b₀, mul_assoc] using free
  -- For `m ∈ b 𝒪 b⁻¹` take the vector `w` of `b⁻¹ m b ∈ 𝒪`.
  have conj_mem : (b⁻¹.1 * m * b).map (algebraMap _ _) ∈ 𝒪 := by
    simpa [← eq, units_smul_def, -coe_units_inv] using! mem_smul_set_iff_inv_smul_mem.1 hm
  obtain ⟨w, mem, ne, fixed⟩ := marks _ conj_mem
  refine ⟨w, mem, ne, fun h commute ↦ fixed _ ?_⟩
  -- If `h` commutes with `m` modulo `r`, their conjugates by `b₀⁻¹` commute.
  have conj : Commute (b₀⁻¹.1 * h * b₀) (b₀⁻¹.1 * m.map toZMod * b₀) :=
    commute.map (MulSemiringAction.toRingHom _ _ (toConjAct b₀⁻¹))
  simpa [b₀, -coe_units_inv] using! conj

end HermitianDatum
