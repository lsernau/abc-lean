import Lib.LinearAlgebra.Denominator.Projector
import Lib.MixedDomain.Theta.Coset

/-!
# Reduction theory for mixed domains

This file bounds the complexity of those integral translates of a special subdomain that meet a
Siegel set. Let `M` be a mixed Shimura datum with Lie algebra `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W` and domain
`X × V_ℝ × W_ℂ`; the points of a Siegel set (`reducedSet`) are called reduced. Bounds are values
`σ s` of a growth scale, in which a step in `s` allows raising a bound to the power `σ.dim s`. Small
means at most `σ (s + c)` for an absolute constant `c`; a rational subspace is small if it is
spanned by small integer vectors. The datum has size at most `σ.dim s` (`SizeLE`).

An integral translate of the special subdomain of a small subalgebra `U`, if it contains a reduced
point, is again the special subdomain of a small subalgebra (`exists_specialSubdomain_eq_smul`).
Indeed, integral automorphisms preserve the denominators of the orthogonal projections onto the
graded parts of `U` in `𝔢` and `V`, and at a reduced point a small denominator gives a small basis.
An isogeny with a small matrix then gives a small subalgebra with these graded parts.
`Lib.MixedDomain.Reduction.WeaklySpecial` uses this to count translates.

Reference: Daw, Orr, Quantitative reduction theory and unlikely intersections, 2019, Thm 1.1, 1.2;
Orr, Height bounds and the Siegel property, 2016, Thm 1.1.
-/

open Matrix Module Complex

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {U : LieSubalgebra ℚ (M.LieAlg ℚ)} {p : M.Point} {σ : GrowthScale}
  {s b b' : ℕ}

/-! ### Reduced points and small data -/

theorem Point.norm_le_iff {B : ℝ} : ‖p‖ ≤ B ↔ ‖p.y‖ ≤ B ∧ ‖p.v‖ ≤ B ∧ ‖p.s‖ ≤ B :=
  norm_prod_le_iff.trans (and_congr_right' norm_prod_le_iff)

variable (M) in
/-- The Siegel set of size `b` of the mixed domain: the points `(y, v, s)` such that `y` lies in the
Siegel set of size `b` of the pure domain, and the coordinates of `v` and of `Re s` are at most `b`
in absolute value. Its points are called reduced. -/
def reducedSet (b : ℕ) : Set M.Point :=
  {p | p.y ∈ M.pure.siegelSet 1 b ∧ ‖p.v‖ ≤ b ∧ ∀ k, |(p.s k).re| ≤ b}

theorem reducedSet_mono (le : b ≤ b') : M.reducedSet b ⊆ M.reducedSet b' :=
  fun _ ⟨reduced, v_le, s_le⟩ ↦ ⟨HermitianDatum.siegelSet_mono (mod_cast le) reduced,
    v_le.trans (mod_cast le), fun k ↦ (s_le k).trans (mod_cast le)⟩

/-- A pair of reduced points is a reduced point of the product datum, with the same bound. -/
theorem pair_mem_reducedSet {n' α' β'} [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']
    {M' : PolarizedMixedDatum n' α' β'} {q : M'.Point} (hp : p ∈ M.reducedSet b)
    (hq : q ∈ M'.reducedSet b) :
    p.pair q ∈ (M.prod M').reducedSet b := by
  obtain ⟨reduced, v_le, s_le⟩ := hp
  obtain ⟨reduced', v_le', s_le'⟩ := hq
  refine ⟨HermitianDatum.append_mem_siegelSet_one reduced reduced', ?_, Sum.rec s_le s_le'⟩
  rw [pi_norm_le_iff_of_nonneg b.cast_nonneg] at v_le v_le' ⊢
  rintro ((i | i) | (i | i))
  exacts [v_le (.inl i), v_le' (.inl i), v_le (.inr i), v_le' (.inr i)]

/-- If `‖y‖ ≤ σ s`, the matrix by which `y` acts on `V_ℝ` has entries at most `σ (s + 2)` in
absolute value. -/
theorem SizeLE.abs_rep_real_le (size : M.SizeLE (σ.dim s)) {y : Fin n → ℝ} (y_le : ‖y‖ ≤ σ s)
    (i j : α ⊕ α) : |M.rep ℝ y i j| ≤ σ (s + 2) := by
  rw [rep_apply]
  small [size.pure.dim_le, size.ρ]

/-- If `‖y‖ ≤ σ s`, the complex structure of the abelian fibre over `y` has entries at most
`σ (s + 3)` in absolute value. -/
theorem SizeLE.abs_complexStructure_le (size : M.SizeLE (σ.dim s)) {y : Fin n → ℝ}
    (hy : y ∈ M.pure.domain) (y_le : ‖y‖ ≤ σ s) (i j : α ⊕ α) :
    |(M.τ y).complexStructure i j| ≤ σ (s + 3) := by
  rw [M.complexStructure_eq hy, neg_smul]
  small [size.abs_rep_real_le y_le]

/-- Let `σ.dim s` bound the ranks and structure constants of the datum, for a growth scale `σ`. At a
point `y` of the hermitian domain with `‖y‖ ≤ σ s`, the Hodge form of `V` and the standard form
bound each other up to the factor `σ (s + 6)`. -/
theorem SizeLE.isComparable_fibreHodgeForm_one (size : M.SizeLE (σ.dim s)) {y : Fin n → ℝ}
    (hy : y ∈ M.pure.domain) (y_le : ‖y‖ ≤ σ s) :
    IsComparable (σ (s + 6)) (M.fibreHodgeForm y) 1 := by
  -- Up to sign, the form and its inverse have the entries of the complex structure.
  obtain ⟨form_le, inv_le⟩ := forall_and.1 fun i =>
    SiegelSpace.abs_polarizationForm_apply_le (size.abs_complexStructure_le hy y_le) i i
  rw [← fibreHodgeForm_eq hy] at form_le inv_le
  exact (posDef_fibreHodgeForm hy).isComparable_one_of_diag_le_of_inv_diag_le
    (le_of_abs_le <| form_le ·) (le_of_abs_le <| inv_le ·) (by small [size.card_α])
    (σ.one_le_cast _)

/-! ### Orr's theorem -/

/-- A uniform bound for the moment map `v ↦ E(v, ρ(·) v)` of the representation `ρ` of `𝔢` on `V`.
Here `E` is twice the polarisation, so `fibreHodgeForm x` is the Gram matrix of `E(·, ρ(x) ·)`. For
`x ∈ 𝔢_ℝ` and `v ∈ V_ℝ` one has `E(v, ρ(x) v)² ≤ C ‖v‖⁴ ‖x‖²`, in the Hodge norms at any point `y`
of the hermitian domain. The constant `C = σ (s + 13)`, a term of the rapidly growing sequence `σ`,
does not depend on `y`; `σ.dim s` bounds the dimensions and structure constants of the datum. -/
theorem SizeLE.sq_fibreHodgeForm_le (size : M.SizeLE (σ.dim s)) {y : Fin n → ℝ}
    (hy : y ∈ M.pure.domain) (x : Fin n → ℝ) (v : α ⊕ α → ℝ) : (v ⬝ᵥ M.fibreHodgeForm x *ᵥ v) ^ 2 ≤
      σ (s + 13) * (v ⬝ᵥ M.fibreHodgeForm y *ᵥ v) ^ 2 * M.pure.hodgeNormSq y x := by
  -- Let `Q` be the Hodge form at `y`, and `u = ρ(y) v`. As `ρ(y)` is skew with the square `-1/4`,
  -- we have `E(v, ·) = 4 Q(u, ·)`. Use Cauchy–Schwarz, and bound the operator norm of `ρ(x)`.
  have posDef := posDef_fibreHodgeForm hy
  set q := v ⬝ᵥ M.fibreHodgeForm y *ᵥ v
  have nonneg : 0 ≤ q := posDef.posSemidef.dotProduct_mulVec_nonneg v
  let u := M.rep ℝ y *ᵥ v
  have moment (x) :
      u ⬝ᵥ M.fibreHodgeForm y *ᵥ M.rep ℝ x *ᵥ v = v ⬝ᵥ M.fibreHodgeForm x *ᵥ v / 4 := by
    rw [← dotProduct_transpose_mul_mul_mulVec]
    simp [fibreHodgeForm, ← mul_assoc, transpose_rep_mul_J, mul_assoc (J α ℝ),
      rep_mul_self_of_mem_domain hy, smul_mulVec, neg_mulVec, field]
  have basis_le (i a b) : |M.rep ℝ (Pi.single i 1) a b| ≤ σ s := by
    simpa [rep] using by small [size.ρ]
  -- The adjoint of `ρ(x)` is `-ρ(θ x)`, and the trace of their product bounds the squared norm.
  have adjoint := M.pure.transpose_map_mul M.rep_lie_eq_commutator (rep_mul_self_of_mem_domain hy)
    M.isPolarizedRep.skew
  have stretch : M.rep ℝ x *ᵥ v ⬝ᵥ M.fibreHodgeForm y *ᵥ M.rep ℝ x *ᵥ v ≤
      σ (s + 10) * M.pure.hodgeNormSq y x * q := by
    grw [posDef.form_mulVec_le_trace_mul posDef.posSemidef (adjoint x)]
    exact mul_le_mul_of_nonneg_right (size.pure.sizeIn.trace_map_mul_le
      (HermitianDatum.mem_periodPoints hy) M.rep_lie_eq_commutator (by small [size.card_α])
      basis_le x) nonneg
  have x_nonneg := HermitianDatum.hodgeNormSq_nonneg hy x
  calc _ = 16 * (u ⬝ᵥ M.fibreHodgeForm y *ᵥ M.rep ℝ x *ᵥ v) ^ 2 := by
        rw [moment]
        ring
    _ ≤ 16 * (q / 4 * (σ (s + 10) * M.pure.hodgeNormSq y x * q)) := by
        grw [posDef.posSemidef.dotProduct_mulVec_sq_le, moment y, stretch]
    _ = 4 * σ (s + 10) * q ^ 2 * M.pure.hodgeNormSq y x := by ring
    _ ≤ _ := by
        gcongr
        small

/-- The moment map of an integral vector is small at a reduced point. Let `E` be twice the
polarisation of `V` and `ρ` the representation of `𝔢` on `V`. Let `σ.dim s` bound the datum, and let
`y` lie in the Siegel set of size `σ s`, with the Cartan involution `θ` and the Hodge form `Q` on
`V`. For integral `v` and for `x` with entries at most `σ s` one has
`|E(v, ρ(θ x) v)| ≤ σ (s + 21) Q(v, v)²`, where the term `σ (s + 21)` of the rapidly growing
sequence `σ` is a crude bound for the constant. -/
theorem SizeLE.abs_fibreHodgeForm_cartanInvolution_le (size : M.SizeLE (σ.dim s)) {y : Fin n → ℝ}
    (reduced : y ∈ M.pure.siegelSet 1 (σ s)) {m : α ⊕ α → ℤ} {v : α ⊕ α → ℝ} (hv : v = (↑) ∘ m)
    {x : Fin n → ℝ} (x_le : ‖x‖ ≤ σ s) :
    |v ⬝ᵥ M.fibreHodgeForm (M.pure.cartanInvolution y *ᵥ x) *ᵥ v| ≤
      σ (s + 21) * (v ⬝ᵥ M.fibreHodgeForm y *ᵥ v) ^ 2 := by
  -- Let `w` be the dual vector of the linear form `x ↦ E(v, ρ(x) v)` for the Hodge form `H` of `𝔢`.
  obtain ⟨hy, reduced⟩ := HermitianDatum.mem_siegelSet_one_iff.1 reduced
  have dim_le := size.pure.dim_le
  set H := M.pure.hodgeForm y
  set q := v ⬝ᵥ M.fibreHodgeForm y *ᵥ v
  obtain ⟨w, dual : ∀ x, w ⬝ᵥ H *ᵥ x = v ⬝ᵥ M.fibreHodgeForm x *ᵥ v⟩ :=
    HermitianDatum.IsPolarizedRep.exists_dotProduct_mulVec_eq_moment _ _ reduced.posDef.isUnit v
  -- The form is integral, and an integer is at most its square. So `w` lies in a multiple of the
  -- cell of `H`, which is bounded.
  have cell : w ∈ H.cell (σ (s + 13) * q ^ 2) := fun k =>
    have integer : w ⬝ᵥ H *ᵥ (↑) ∘ k = (bilinForm (2 • -J α ℤ * M.rep ℤ k) m m : ℤ) := by
      have cast : (M.rep ℤ k).map (↑) = M.rep ℝ ((↑) ∘ k) := M.map_rep k (Int.castRingHom ℝ)
      rw [dual, ← bilinForm_intCast, bilinForm_apply, map_mul_intCast, cast]
      simp [hv, fibreHodgeForm, Matrix.map_neg, Matrix.map_add, map_intCast_J, two_smul]
    calc w ⬝ᵥ H *ᵥ (↑) ∘ k ≤ (w ⬝ᵥ H *ᵥ (↑) ∘ k) ^ 2 := integer ▸ mod_cast Int.le_self_sq _
      _ ≤ σ (s + 13) * q ^ 2 * M.pure.hodgeNormSq y ((↑) ∘ k) :=
        dual _ ▸ size.sq_fibreHodgeForm_le hy _ v
  have short : ‖w‖ ≤ σ (s + 4) * (σ (s + 13) * q ^ 2) :=
    reduced.norm_le_mul (by simpa) cell (by positivity)
  -- Moreover `H θ` is minus the Killing form `K`, which has small entries.
  let K := M.pure.killing ℝ
  have twisted : H * M.pure.cartanInvolution y = -K := by
    simp [H, K, LieLattice.hodgeForm, mul_assoc,
      M.pure.cartanInvolution_mul_self (HermitianDatum.mem_periodPoints hy)]
  have K_le : ∀ i j, |K i j| ≤ σ (s + 3) := size.pure.sizeIn.abs_killing_le
  have image_le (i) : |(K *ᵥ x) i| ≤ σ (s + 13) := by small
  calc |v ⬝ᵥ M.fibreHodgeForm (M.pure.cartanInvolution y *ᵥ x) *ᵥ v|
    _ = |w ⬝ᵥ K *ᵥ x| := by simp [← dual, twisted, neg_mulVec]
    _ ≤ Fintype.card (Fin n) * (σ (s + 4) * (σ (s + 13) * q ^ 2) * σ (s + 13)) :=
      abs_dotProduct_le_card_mul (fun i => (norm_le_pi_norm w i).trans short) image_le
    _ = Fintype.card (Fin n) * σ (s + 4) * σ (s + 13) * σ (s + 13) * q ^ 2 := by ring
    _ ≤ σ (s + 21) * q ^ 2 := by
      gcongr
      small

/-- **A weak form of Orr's theorem**, which classically says that the representation on `V` maps
a Siegel set into finitely many rational translates of a Siegel set. If `y` lies in the Siegel set
of size `σ s` of the pure domain, the Hodge form `Q` of `V` at `y` is weakly reduced:
`|Q(m, eᵢ)| ≤ σ (s + 21) Q(m, m)` for all integral `m` and all standard basis vectors `eᵢ`. -/
theorem SizeLE.isWeaklyReduced_fibreHodgeForm (size : M.SizeLE (σ.dim s)) {y : Fin n → ℝ}
    (reduced : y ∈ M.pure.siegelSet 1 (σ s)) :
    (M.fibreHodgeForm y).IsWeaklyReduced (σ (s + 21)) := by
  -- Up to sign, `Q(eᵢ, v)` is twice a coordinate of `u = ρ(y) v`. The Hodge form `Q₀` at the base
  -- point `b` is near `1`, and `4 Q₀(u, u)`, the moment of `v` at `θ b`, was just bounded.
  have posDef := posDef_fibreHodgeForm reduced.1
  let b := M.pure.base
  refine ⟨posDef, fun m i => ?_⟩
  set v : α ⊕ α → ℝ := (↑) ∘ m with hv
  set q := v ⬝ᵥ M.fibreHodgeForm y *ᵥ v
  have nonneg : 0 ≤ q := posDef.posSemidef.dotProduct_mulVec_nonneg v
  let Q₀ := M.fibreHodgeForm b
  let u := M.rep ℝ y *ᵥ v
  have length : 4 * (u ⬝ᵥ Q₀ *ᵥ u) ≤ σ (s + 21) * q ^ 2 :=
    (M.isPolarizedRep.moment_cartanInvolution reduced.1 v b).ge.trans <| le_of_abs_le <|
      size.abs_fibreHodgeForm_cartanInvolution_le reduced hv size.norm_base_le
  have near : IsComparable (σ (s + 21)) Q₀ 1 :=
    (size.isComparable_fibreHodgeForm_one M.pure.base_mem_domain size.norm_base_le).mono (by small)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc (M.fibreHodgeForm y *ᵥ v) i ^ 2
    _ = (2 * u i.swap) ^ 2 := by
      cases i <;>
        simp [u, fibreHodgeForm, J, neg_mulVec, smul_mulVec, ← mulVec_mulVec, fromBlocks_mulVec]
    _ ≤ σ (s + 21) * (4 * (u ⬝ᵥ Q₀ *ᵥ u)) := by linarith [near.sq_apply_le u i.swap]
    _ ≤ σ (s + 21) * (σ (s + 21) * q ^ 2) := by gcongr
    _ = (σ (s + 21) * q) ^ 2 := by ring

/-! ### Abelian subvarieties -/

variable {B : Submodule ℚ (α ⊕ α → ℚ)} {y : Fin n → ℝ}

namespace IsAbelianSubspace

variable (stable : M.IsAbelianSubspace y B)
include stable

/-- What is orthogonal to an abelian subspace for the polarisation is also orthogonal to it for the
(positive definite) Hodge form. -/
theorem sharesOrthogonalComplement :
    (J α ℚ).SharesOrthogonalComplement (M.fibreHodgeForm y) B := by
  -- The Hodge form is `Cᵀ J` for the operator `C = 2 ρ(y)`, which preserves `B_ℝ`.
  refine (posDef_fibreHodgeForm stable.mem).sharesOrthogonalComplement (C := (2 : ℝ) • M.rep ℝ y)
    ?_ (by simpa [smul_mulVec] using stable.mulVec_mem)
  rw [← Rat.coe_castHom, map_J]
  simp [transpose_rep_mul_J, fibreHodgeForm]

variable (size : M.SizeLE (σ.dim s)) (small : B.SpanSizeLE (σ s))
include size small

/-- **Poincaré reducibility**, with bounds. Let the datum have size at most `σ.dim s` (`SizeLE`),
and let `B ⊆ V` define an abelian subvariety of the fibre over `y` (`IsAbelianSubspace`) and be
spanned by integer vectors with entries at most `σ s`. Then `B` has a complement that defines an
abelian subvariety of the same fibre and is spanned by integer vectors with entries at most
`σ (s + 18)`; the eighteen steps pay for an orthogonal complement and a preimage. -/
theorem exists_spanSizeLE_isCompl : ∃ A : Submodule ℚ (α ⊕ α → ℚ),
    A.SpanSizeLE (σ (s + 18)) ∧ IsCompl B A ∧ M.IsAbelianSubspace y A := by
  have card_le : Fintype.card (α ⊕ α) ≤ σ.dim (s + 10) := by small [size.card_α]
  let G := J α ℚ
  have preimage : G.perp B = (perp 1 B).comap G.mulVecLin := by
    ext
    simp [mem_perp]
  have perp_small : (G.perp B).SpanSizeLE (σ (s + 18)) := by
    simpa only [preimage, map_intCast_J] using
      ((small.perp_one size.card_sum).mono (by small)).comap card_le card_le (σ.natAbs_J_le _)
  -- The matrix `ρ(y)` is skew and preserves `B`.
  have skew : (M.rep ℝ y)ᵀ * G.map (algebraMap ℚ ℝ) = -(G.map (algebraMap ℚ ℝ) * M.rep ℝ y) := by
    simp [G, map_J, transpose_rep_mul_J]
  have perp_stable : M.IsAbelianSubspace y (G.perp B) := by
    refine ⟨stable.mem, ?_⟩
    rw [Submodule.realSpan, ← perp_piBaseChange]
    exact fun _ => mulVec_mem_perp_of_skew skew stable.mulVec_mem
  exact ⟨_, perp_small, stable.sharesOrthogonalComplement.nondegenerateOn.isCompl, perp_stable⟩

end IsAbelianSubspace

/-- **A small stabiliser.** Let `σ.dim s` bound the ranks and structure constants of the datum, for
a growth scale `σ`. Let `B ⊆ V` define an abelian subvariety of the fibre over `y`, and let `H` be a
subalgebra of `𝔢` whose real span contains `y`, both spanned by integer vectors with entries at most
`σ s`. Then `H` has a subalgebra `Z` that preserves `B`, whose real span still contains `y`, and
that is spanned by integer vectors with entries at most `σ (s + 40)`; the forty steps of the scale
pay for a normaliser, a projection and an intersection. -/
theorem IsAbelianSubspace.exists_stabilizing_subalgebra_mem_realSpan
    (stable : M.IsAbelianSubspace y B) (size : M.SizeLE (σ.dim s)) (hB : B.SpanSizeLE (σ s)) {H}
    (pure : Submodule.IsSubalgebra H) (y_mem : y ∈ H.realSpan) (hH : H.SpanSizeLE (σ s)) :
    ∃ Z ≤ H, Z.SpanSizeLE (σ (s + 40)) ∧ Submodule.IsSubalgebra Z ∧ y ∈ Z.realSpan ∧
      ∀ x ∈ Z, ∀ v ∈ B, M.rep ℚ x *ᵥ v ∈ B := by
  -- Intersect `H` with the pure part `U` of the normaliser of `N = B ⊕ W`.
  have bot := HermitianDatum.isNormalisedSubalgebra_bot stable.mem
  let N := graded (B := B) (L := ⊤) ⊥ bot.isSubalgebra (by simp) (by simp)
  let U := purePart N.normalizer
  have origin : IsNormalizedBy N (.mk y 0 0) :=
    IsAbelianSubspace.isNormalizedBy_graded stable (zero_mem _)
  have hN : N.SpanSizeLE (σ s) := spanSizeLE_graded bot_le hB Submodule.spanSizeLE_top
  have hU : U.SpanSizeLE (σ (s + 20 + 10)) :=
    (hN.normalizer size).purePart (size.mono (by small))
  have hZ : (H ⊓ U).SpanSizeLE (σ (s + 20 + 10 + 6)) :=
    (hH.mono (by small)).inf hU (by small [size.pure.dim_le])
  -- The normaliser preserves the abelian part `B` of `N`.
  have preserves : ∀ x ∈ U, ∀ v ∈ B, M.rep ℚ x *ᵥ v ∈ B := by
    simpa only [N, parts_graded] using rep_mulVec_mem_abelianPart (V := N) le_rfl
  exact ⟨H ⊓ U, inf_le_left, hZ.mono (by small), pure.inf isSubalgebra_purePart,
    Submodule.piBaseChange_inf.ge ⟨y_mem, origin.y_mem_realSpan⟩, fun x hx => preserves x hx.2⟩

/-! ### Isogenies -/

section Isogeny

variable {a : M.Aut} {t : ℕ}

/-- The matrix of the isogeny `p ↦ a • t p` is that of `a` times the dilation by `t`. -/
theorem map_matrix_isogeny {R : Type} [CommRing R] :
    (isogeny t a).matrix.map (↑) = M.adjointRep R a * M.dilation (t : R) := by
  rw [isogeny, Hom.comp, map_mul_intCast, ← map_adjointRep]
  congr
  simp [Hom.blockDiagonal, dilation, LieAlg.mk, ← diagonal_one]

/-- The isogeny `p ↦ a • t p` acts on `P_ℚ` by the graded map with blocks `1`, `γ`, `t g` and `t²`,
followed by the translation `(4 l, m)` of `a`. Here `(γ, g)` is the linear part of `a`. -/
theorem lie_isogeny_eq_expAd (c : M.LieAlg ℚ) :
    (isogeny t a).lie c = M.expAd ((4 : ℚ) • (↑) ∘ a.l) ((↑) ∘ a.m)
      (.mk c.t (a.γ.1.1.map (↑) *ᵥ c.x) ((t : ℚ) • a.g.1.map (↑) *ᵥ c.v) ((t ^ 2 : ℚ) • c.s)) := by
  rw [Hom.lie_apply, map_matrix_isogeny, ← mulVec_mulVec, adjointRep_mulVec]
  simp [dilation_mulVec, Aut.linearMatrix_mulVec, mulVec_smul]

variable (a t) in
/-- An isogeny is bijective on the rational Lie algebra. -/
theorem bijective_lie_isogeny [NeZero t] : Function.Bijective (isogeny t a).lie := by
  have unit : IsUnit ((isogeny t a).matrix.map ((↑) : ℤ → ℚ)) := by
    rw [map_matrix_isogeny]
    exact ((Group.isUnit a).map _).mul (isUnit_dilation (NeZero.ne _))
  exact unit.smul_bijective

/-- A vector `b = (1, 0, v, s)` of `P_ℚ` is a conjugate of the grading element `w` by a rational
translation. Some isogeny, a multiplication followed by an integral translation, takes it to `w`. -/
theorem exists_lie_isogeny_eq_weight {b : M.LieAlg ℚ} (t_eq : b.t = 1) (x_eq : b.x = 0) :
    ∃ (t : ℕ) (_ : NeZero t) (l m : _ → ℤ),
      (isogeny t (M.intTranslation l m)).lie b = .mk 1 0 0 0 := by
  -- Let `t b = 4 e` with `e` integral. Multiply by `t` and translate by `(t v, t² s / 2)`.
  obtain ⟨t, t_pos, e : M.LieAlg ℤ, e_eq⟩ := Submodule.exists_intCast_eq_nsmul ((4 : ℚ)⁻¹ • b)
  replace e_eq (i) : (e i : ℚ) = t / 4 * b i := by
    simpa [div_eq_mul_inv, mul_assoc] using congrFun e_eq i
  have v_eq : (4 : ℚ) • (↑) ∘ e.v = (t : ℚ) • b.v := by
    ext
    simp [LieAlg.v, e_eq, field]
  have s_eq : (↑) ∘ ((2 * t) • e.s) = (t ^ 2 / 2 : ℚ) • b.s := by
    ext
    simp [LieAlg.s, e_eq]
    ring
  refine ⟨t, ⟨t_pos.ne'⟩, e.v, (2 * t) • e.s, ?_⟩
  simp only [lie_isogeny_eq_expAd, intTranslation, v_eq, s_eq]
  -- The exponential of `(l, m)` subtracts `(l, 2 m)` from `(t v, t² s)`, as `ψ(t v, t v) = 0`.
  ext <;> simp [t_eq, x_eq]
  ring

variable (a t) in
/-- An isogeny with the linear part `(γ, g)` maps the pure part (in `𝔢`) of any subalgebra by `γ`
and its abelian part (in `V`) by `g`. It does not change the toric part (in `W`). -/
theorem parts_map_isogeny [NeZero t] (U : LieSubalgebra ℚ (M.LieAlg ℚ)) :
    let V := U.map (isogeny t a).lie
    purePart V = (purePart U).map (a.γ.1.1.map (↑)).mulVecLin ∧
      abelianPart V = (abelianPart U).map (a.g.1.map (↑)).mulVecLin ∧
      toricPart V = toricPart U := by
  -- The parts consist of the leading components of the vectors of `U`. The graded map is injective,
  -- and a translation does not change the leading component of a vector.
  intro V
  have ne : (t : ℚ) ≠ 0 := NeZero.ne _
  have injective {ι : Type} [Fintype ι] [DecidableEq ι] {e : Matrix ι ι ℤ} (unit : IsUnit e)
      (x : ι → ℚ) : e.map (↑) *ᵥ x = 0 ↔ x = 0 :=
    (unit.map (Int.castRingHom ℚ).mapMatrix).smul_eq_zero
  -- The image of `(w, x, v, s)` begins with `(w, γ x)`. If these vanish, so do `w` and `x`, and
  -- `t g v` comes next. If this vanishes too, so does `v`, and `t² s` is left.
  have leading : purePart V = (purePart U).map (a.γ.1.1.map (↑)).mulVecLin ∧
      abelianPart V = (abelianPart U).map ((t : ℚ) • (a.g.1.map (↑)).mulVecLin) ∧
      toricPart V = (toricPart U).map ((t ^ 2 : ℚ) • LinearMap.id) := by
    refine ⟨?_, ?_, ?_⟩ <;> ext1 <;>
      simp [purePart, abelianPart, toricPart, V, lie_isogeny_eq_expAd, ne,
        injective a.γ.1.isUnit, injective (SymplecticGroup.isUnit a.g),
        LieAlg.exists_iff M, LieAlg.ext_iff]
  -- Nonzero scalars do not change a subspace.
  rwa [Submodule.map_smul _ _ _ ne, Submodule.map_smul _ _ _ (pow_ne_zero 2 ne),
    Submodule.map_id] at leading

/-- **A fundamental set for a subgroup of a fibre.** Let `B ⊆ V` and `L ⊆ W`, with `[B, B] ⊆ L`, be
spanned by integer vectors with entries at most `σ s`, and let `σ.dim s` bound the datum. Let `y`
lie in the Siegel set of size `σ s` of the pure domain. Then every point of the subgroup `B_ℝ × L_ℂ`
of the fibre over `y` (`coset`) has an integral translate that lies both in this subgroup and in the
Siegel set of size `σ (s + 5)` of the mixed domain (`reducedSet`). -/
theorem exists_intTranslation_smul_mem_coset_inter_reducedSet {L} {x} (size : M.SizeLE (σ.dim s))
    (abelian : B.SpanSizeLE (σ s)) (toric : L.SpanSizeLE (σ s))
    (pairs : Submodule.map₂ (M.pairing ℚ) B B ≤ L) (reduced : y ∈ M.pure.siegelSet 1 (σ s))
    (mem : x ∈ M.coset B L y) :
    ∃ b c, M.intTranslation b c • x ∈ M.coset B L y ∩ M.reducedSet (σ (s + 5)) := by
  -- By rounding, choose `b ∈ B` to make the coordinate `v` small, then `c ∈ L` to make `Re s`
  -- small.
  obtain ⟨b, hb, b_le⟩ := abelian.exists_abs_add_le size.card_sum (B.realSpan.smul_mem 4⁻¹ mem.2.1)
  obtain ⟨c, hc, c_le⟩ := toric.exists_abs_add_le size.card_β (Submodule.re_comp_mem_realSpan
    (intTranslation_smul_mem_coset pairs hb (c := 0) (by simp) mem).2.2)
  have on_coset := intTranslation_smul_mem_coset pairs hb hc mem
  refine ⟨b, c, on_coset, ?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_,
    fun k => ?_⟩
  · rw [on_coset.1]
    exact HermitianDatum.siegelSet_mono (by small) reduced
  · calc _ = |4 * (b j + ((4 : ℝ)⁻¹ • x.v) j)| := by
          simp [intTranslation_smul, Point.translate, mul_add]
      _ ≤ _ := by small
  · calc _ = |c k + (re ∘ (M.intTranslation b 0 • x).s) k| := by
          simp [intTranslation_smul, Point.translate, add_assoc]
      _ ≤ _ := by small

variable {l : α ⊕ α → ℤ} {m : β → ℤ} (size : M.SizeLE (σ.dim s)) (t_le : t ≤ σ s)
include size t_le

/-- **An isogeny between reduced points is small.** Let the isogeny that multiplies by `t ≤ σ s` in
the fibres and then applies an integral automorphism `a` with trivial linear part take a point of
the Siegel set of size `σ s` to another one. Then its matrix has entries at most `σ (s + 40)`. -/
theorem sizeLE_isogeny (linear : a.γ = 1 ∧ a.g = 1) (source : p ∈ M.reducedSet (σ s))
    (target : a • p.dilate t ∈ M.reducedSet (σ s)) : (isogeny t a).SizeLE (σ (s + 40)) := by
  -- Let `a` translate by `(4 l, m)`. The image `x` has the coordinates `4 l + t v` and
  -- `m + t² s + 2 t ψ(l, v)`. So `l` and `m` are small.
  set x := a • p.dilate t
  obtain ⟨-, v_le, s_le⟩ : _ ∧ ‖p.v‖ ≤ σ s ∧ ∀ k, |(p.s k).re| ≤ σ s := source
  obtain ⟨-, v_le', s_le'⟩ : _ ∧ ‖x.v‖ ≤ σ s ∧ ∀ k, |(x.s k).re| ≤ σ s := target
  have l_le (j) : (a.l j).natAbs ≤ σ (s + 2) := Int.natAbs_le_iff_abs_cast_le.2 <|
    calc |(a.l j : ℝ)| ≤ |4 * (a.l j : ℝ)| := by simp [le_mul_of_one_le_left]
      _ = |x.v j - t * p.v j| := by simp [x, linear]
      _ ≤ _ := by small
  have m_le (k) : (a.m k).natAbs ≤ σ (s + 12) := Int.natAbs_le_iff_abs_cast_le.2 <|
    calc |(a.m k : ℝ)|
      _ = |(x.s k).re - t ^ 2 * (p.s k).re - 2 * t * M.pairing ℝ ((↑) ∘ a.l) p.v k| := by
          simp [x, linear, sq]
          ring_nf
      _ ≤ (σ (s + 12) : ℝ) := by
          rw [pairing_apply]
          small [size.card_α, size.natAbs_ψ_le]
  -- The matrix is `1 + ad m + 4 ad l + 8 (ad l)²` times the diagonal matrix of `1`, `t` and `t²`.
  let A := M.adMatrix ℤ (.mk 0 0 0 a.m)
  let L := M.adMatrix ℤ (.mk 0 0 a.l 0)
  have series : (isogeny t a).matrix = (1 + A + 4 • L + 8 • (L * L)) * M.dilation (t : ℤ) := by
    refine (map_matrix_isogeny (R := ℤ)).trans (congrArg (· * _) ?_)
    simp [A, L, adjointRep, Aut.linearMatrix, linear, Function.comp_def]
  have A_le : ∀ i j, (A i j).natAbs ≤ σ (s + 12 + 8) :=
    SizeLE.natAbs_adMatrix_le (size.mono (by small)) (by simp [LieAlg.mk, m_le])
  have L_le : ∀ i j, (L i j).natAbs ≤ σ (s + 2 + 8) :=
    SizeLE.natAbs_adMatrix_le (size.mono (by small)) (by simp [LieAlg.mk, l_le])
  intro i j
  have power_le : (M.dilation (t : ℤ) j j).natAbs ≤ σ (s + 1) := by
    obtain _ | _ | _ | _ := j <;> simp [dilation, LieAlg.mk] <;> small
  simp only [series, dilation, mul_diagonal, diagonal_apply_eq, Matrix.add_apply,
    Matrix.smul_apply] at power_le ⊢
  small [(natAbs_one_apply_le i j).trans (σ.one_le s), size.pure.dim_le, size.card_α, size.card_β]

variable (pos : 1 ≤ t) {L : Submodule ℚ (β → ℚ)} (reduced : p ∈ M.reducedSet (σ s))
  (abelian : B.SpanSizeLE (σ s)) (toric : L.SpanSizeLE (σ s))
  (pairs : Submodule.map₂ (M.pairing ℚ) B B ≤ L)
  (mem : M.intTranslation l m • p.dilate t ∈ M.coset B L p.y)
include pos reduced abelian toric pairs mem

/-- An unbounded integral translation can be replaced by a bounded endomorphism. Let `B ⊆ V` and
`L ⊆ W`, with `[B, B] ⊆ L`, be spanned by integer vectors with entries at most `σ s`. Let `p` lie in
the Siegel set of size `σ s`, and let an integral translate of its multiple by `t`, `0 < t ≤ σ s`,
lie in the subgroup `B_ℝ × L_ℂ` of its fibre. Then so does `κ p`, for an endomorphism `κ` with
entries at most `σ (s + 45)`. Moreover, like multiplication by `t`, pulling back by `κ` does not
change the graded parts in `𝔢`, `V` and `W` of any subalgebra. -/
theorem exists_sizeLE_hom_mem_coset :
    ∃ κ : M.Hom M, κ.SizeLE (σ (s + 45)) ∧ κ p ∈ M.coset B L p.y ∧
    ∀ U : LieSubalgebra ℚ (M.LieAlg ℚ), purePart (U.comap κ.lie) = purePart U ∧
      abelianPart (U.comap κ.lie) = abelianPart U ∧ toricPart (U.comap κ.lie) = toricPart U := by
  -- Translate further, to a reduced point of the coset. It is the image of `p` under an isogeny
  -- `κ`, which is therefore small.
  obtain ⟨b, c, on_coset, rounded⟩ :=
    exists_intTranslation_smul_mem_coset_inter_reducedSet size abelian toric pairs reduced.1 mem
  rw [← mul_smul] at on_coset rounded
  let a := M.intTranslation b c * M.intTranslation l m
  have linear : a.γ = 1 ∧ a.g = 1 := ⟨one_mul 1, one_mul 1⟩
  let κ := isogeny t a
  have κ_le : κ.SizeLE (σ (s + 5 + 40)) := sizeLE_isogeny (size.mono (by small)) (by small) linear
    (reducedSet_mono (by small) reduced) rounded
  refine ⟨κ, κ_le, by rwa [isogeny_apply], fun U => ?_⟩
  -- The linear part of `a` is the identity, and `U` is the image of its preimage.
  have : NeZero t := ⟨by omega⟩
  have image : (U.comap κ.lie).map κ.lie = U := LieSubalgebra.toSubmodule_injective
    (U.toSubmodule.map_comap_eq_of_surjective (bijective_lie_isogeny a t).2)
  simpa [κ, image, linear, eq_comm] using parts_map_isogeny a t (U.comap κ.lie)

/-- **A small special subdomain with prescribed graded parts.** Let `σ.dim s` bound the datum, for a
growth scale `σ`. Let the subalgebra `H ⊆ 𝔢` and the subspaces `B ⊆ V` and `L ⊆ W` be spanned by
integer vectors with entries at most `σ s`, with `[H, B] ⊆ B` and `[B, B] ⊆ L`. Let `p` lie in the
Siegel set of size `σ s`, over a point `p.y ∈ H_ℝ` of the hermitian domain, and let an integral
translate of a multiple `t p`, `0 < t ≤ σ s`, lie in `B_ℝ × L_ℂ`. Then `p` lies in the special
subdomain of a subalgebra that has the graded pieces `H`, `B` and `L` for the weight filtration and
is spanned by integer vectors with entries at most `σ (s + 55)`. -/
theorem exists_spanSizeLE_of_mem_coset {H} (pure : H.IsSubalgebra)
    (acts : ∀ x ∈ H, ∀ v ∈ B, M.rep ℚ x *ᵥ v ∈ B) (y_mem : p.y ∈ H.realSpan)
    (small : H.SpanSizeLE (σ s)) : ∃ U, U.SpanSizeLE (σ (s + 55)) ∧ p ∈ specialSubdomain U ∧
      purePart U = H ∧ abelianPart U = B ∧ toricPart U = L := by
  -- Pull `G = ℚ w ⊕ H ⊕ B ⊕ L` back along a small isogeny `κ`, which moves `p` into `B_ℝ × L_ℂ` and
  -- keeps the graded parts.
  obtain ⟨κ, κ_le : κ.SizeLE (σ (s + 45)), ⟨y_eq : (κ p).y = p.y, on_fibre⟩, parts⟩ :=
    exists_sizeLE_hom_mem_coset size t_le pos reduced abelian toric pairs mem
  let G := graded ⊤ pure acts pairs
  have hG : G.SpanSizeLE (σ s) := spanSizeLE_graded small abelian toric
  have hp : p ∈ M.domain := reduced.1.1
  have image : κ p ∈ specialSubdomain G :=
    mem_specialSubdomain_graded_iff.2 ⟨κ.mapsTo hp, y_eq ▸ y_mem, on_fibre⟩
  have card : Fintype.card M.Index ≤ σ.dim (s + 47) := by small [size.card_index_le]
  have preimage : (G.comap κ.lie).SpanSizeLE (σ (s + 55)) :=
    (hG.mono (by small)).comap card card (κ_le.mono (by small))
  exact ⟨_, preimage, κ.specialSubdomain_comap.ge ⟨hp, image⟩,
    by simpa only [G, parts_graded] using parts G⟩

end Isogeny

/-! ### Translates of special subdomains -/

/-- If `U` is spanned by vectors of size at most `σ s`, then the orthogonal projection onto the
part of `U` in `𝔢` has denominator at most `σ (s + 20)`. -/
theorem SizeLE.den_purePart_le (size : M.SizeLE (σ.dim s)) (small : U.SpanSizeLE (σ s)) :
    M.pure.den (PolarizedMixedDatum.purePart U) ≤ σ (s + 20) :=
  M.pure.den_le_of_spanSizeLE (size.pure.toSizeLE.mono (by small)) (small.purePart size)

/-- If `U` is spanned by vectors of size at most `σ s`, then the projection onto the part of `U` in
`V` that is orthogonal for the polarisation has denominator at most `σ (s + 20)`. -/
theorem SizeLE.den_abelianPart_le (size : M.SizeLE (σ.dim s)) (small : U.SpanSizeLE (σ s)) :
    ((J α ℚ).orthogonalProj (PolarizedMixedDatum.abelianPart U)).den ≤ σ (s + 20) :=
  (den_orthogonalProj_le_of_spanSizeLE (map_intCast_J ..) (by small [size.card_sum])
    (small.abelianPart size) (σ.natAbs_J_le _)).1.trans (by small)

/-- **Equal denominators give small parts.** Let `U` be spanned by vectors of size at most `σ s`.
Let `y` lie in the Siegel set of size `σ s` and normalise the subalgebra
`H ⊆ 𝔢` and the abelian subspace `B ⊆ V`. If the orthogonal projections onto `H` and `B` have the
same denominators as those onto the parts of `U` in `𝔢` and `V`, then `H` and `B` are spanned by
vectors of size at most `σ (s + 50)`. -/
theorem SizeLE.spanSizeLE_of_den_eq (size : M.SizeLE (σ.dim s))
    (small : U.SpanSizeLE (σ s)) {H}
    (hH : M.pure.IsNormalisedSubalgebra H y) (hB : M.IsAbelianSubspace y B)
    (reduced : y ∈ M.pure.siegelSet 1 (σ s))
    (pure : M.pure.den H = M.pure.den (PolarizedMixedDatum.purePart U))
    (abelian : ((J α ℚ).orthogonalProj B).den =
      ((J α ℚ).orthogonalProj (PolarizedMixedDatum.abelianPart U)).den) :
    H.SpanSizeLE (σ (s + 50)) ∧ B.SpanSizeLE (σ (s + 50)) := by
  -- A small basis gives a small denominator, and at a reduced point the converse holds.
  constructor
  · have den_le : M.pure.den H ≤ σ (s + 20) := pure.trans_le (size.den_purePart_le small)
    exact hH.spanSizeLE_of_mem_siegelSet_one (by small [size.pure.dim_le])
      (HermitianDatum.siegelSet_mono (by small) reduced) den_le
  · have den_le : ((J α ℚ).orthogonalProj B).den ≤ σ (s + 20) :=
      abelian.trans_le (size.den_abelianPart_le small)
    exact (hB.sharesOrthogonalComplement.spanSizeLE_of_den_orthogonalProj_le
      (by small [size.card_α]) (size.isWeaklyReduced_fibreHodgeForm reduced)
      (by small)).mono (by small)

open scoped Pointwise

/-- **Quantitative reduction theory for special subdomains.** Let `U` be spanned by vectors of size
at most `σ s`, and let the integral automorphism `a` map a point of the special subdomain of `U`
into the Siegel set of size `σ s`. Then the translate of this subdomain by `a` is the special
subdomain of a subalgebra `V` that is spanned by vectors of size at most `σ (s + 300)`. -/
theorem exists_specialSubdomain_eq_smul (size : M.SizeLE (σ.dim s)) (hU : U.SpanSizeLE (σ s))
    {a : M.Aut} (hp : p ∈ specialSubdomain U) (reduced : a • p ∈ M.reducedSet (σ s)) :
    ∃ V, V.SpanSizeLE (σ (s + 300)) ∧ specialSubdomain V = a • specialSubdomain U := by
  -- The image `V` of `U` has small graded parts, and its subdomain passes through a torsion coset
  -- of small order. These data determine the subdomain, and some small subalgebra has them.
  let V := U.map a.toHom.lie
  have translate : specialSubdomain V = a • specialSubdomain U := a.specialSubdomain_map
  have hV : a • p ∈ specialSubdomain V := translate.ge (Set.smul_mem_smul_set hp)
  -- The isometries `γ` and `g` carry the parts of `U` in `𝔢` and `V` to those of `V` and keep the
  -- denominators of the projections onto them. The part in `W` does not change. For this, see `a`
  -- as the isogeny with `t = 1`.
  have target := isNormalizedBy_of_mem_specialSubdomain hV
  have hB' := target.isAbelianSubspace_abelianPart
  have as_isogeny : (isogeny 1 a).lie = a.toHom.lie := LieHom.ext fun c => by
    simp [Hom.lie_apply, map_matrix_isogeny, Aut.toHom, ← mulVec_mulVec, dilation_mulVec,
      map_adjointRep]
  obtain ⟨pure_map, abelian_map, toric_map⟩ := as_isogeny ▸ parts_map_isogeny a 1 U
  have pure_den : M.pure.den (purePart V) = M.pure.den (purePart U) := by
    rw [pure_map]
    exact (HermitianDatum.isMorphism_of_mem_aut a.γ.2).den_smul
  have abelian_den := den_orthogonalProj_eq (g := (SymplecticGroup.isUnit a.g).unit)
    (G := J α ℚ) (G' := J α ℚ) (by simp [a.transpose_mul_J_mul]) abelian_map.symm
  obtain ⟨pure, abelian⟩ :
      (purePart V).SpanSizeLE (σ (s + 50)) ∧ (abelianPart V).SpanSizeLE (σ (s + 50)) :=
    size.spanSizeLE_of_den_eq hU target.purePart hB' reduced.1 pure_den abelian_den
  have toric : (toricPart V).SpanSizeLE (σ (s + 50)) := by
    rw [toric_map]
    exact (hU.toricPart size).mono (by small)
  -- Take an integer vector `c` of `U` with no component in `𝔢` and with a small nonzero coefficient
  -- of the grading element. Its image `d` under `a` is such a vector of `V`.
  obtain ⟨c, c_mem, ne, c_x, c_le⟩ :
      ∃ c : M.LieAlg ℤ, (↑) ∘ c ∈ U ∧ c.t ≠ 0 ∧ c.x = 0 ∧ c.t.natAbs ≤ σ (s + 8) :=
    hU.exists_t_ne_zero hp size
  let d : M.LieAlg ℤ := M.adjointRep ℤ a *ᵥ c
  have image : a.toHom.lie ((↑) ∘ c) = (↑) ∘ d := (intCast_comp_mulVec ..).symm
  obtain ⟨d_t, d_x⟩ : d.t = c.t ∧ d.x = 0 := by simp [d, adjointRep_mulVec_degree_zero, c_x]
  -- So the subdomain meets the fibre through `a • p` in a torsion coset of small order `q`.
  obtain ⟨q, ⟨pos, q_le⟩, l, m, on_coset⟩ : ∃ q ∈ Set.Icc 1 (σ (s + 12)), ∃ l m,
      M.intTranslation l m • (a • p).dilate q ∈ M.coset (abelianPart V) (toricPart V) _ :=
    exists_bounded_dilate_mem_coset hV ⟨_, c_mem, image⟩ (d_t ▸ ne) d_x (d_t ▸ c_le)
  -- So a small subalgebra whose subdomain contains `a • p` has these parts.
  obtain ⟨V', small, mem, pure_eq, abelian_eq, toric_eq⟩ :
      ∃ V', V'.SpanSizeLE (σ (s + 105)) ∧ a • p ∈ specialSubdomain V' ∧
        purePart V' = purePart V ∧ abelianPart V' = abelianPart V ∧ toricPart V' = toricPart V :=
    exists_spanSizeLE_of_mem_coset (size := size.mono (by small)) (t_le := by small)
      (pos := pos) (reduced := reducedSet_mono (by small) reduced) (mem := on_coset)
      (small := pure) (abelian := abelian) (toric := toric)
      (pairs := map₂_pairing_le_toricPart) (pure := isSubalgebra_purePart)
      (acts := rep_mulVec_mem_abelianPart V.le_normalizer) (y_mem := y_mem_realSpan_purePart hV)
  -- A point and the three parts give the equations of the subdomain.
  refine ⟨V', small.mono (by small), Set.ext fun x => ?_⟩
  rw [← translate, mem_specialSubdomain_iff_of_mem mem, mem_specialSubdomain_iff_of_mem hV, pure_eq,
    abelian_eq, toric_eq]

/-- Let `Γ` be a group of integral automorphisms, and `S` the `Γ`-orbit of a special subdomain whose
subalgebra is spanned by vectors of size at most `σ s`. Let `p` be a point of `S` in the Siegel set
of size `σ s`. Then `S` has a branch through `p` (a special subdomain with the orbit `S`) whose
subalgebra is spanned by vectors of size at most `σ (s + 300)`. -/
theorem IsSpecialOfComplexityLE.exists_small_branch_of_mem_reducedSet {Γ : Subgroup M.Aut} {S}
    (hS : IsSpecialOfComplexityLE Γ S (σ s)) (size : M.SizeLE (σ.dim s)) (hp : p ∈ S)
    (reduced : p ∈ M.reducedSet (σ s)) :
    ∃ U, U.SpanSizeLE (σ (s + 300)) ∧ p ∈ specialSubdomain U ∧
      S = Zariski.orbit Γ (specialSubdomain U) := by
  -- The point is `a q` with `q` in the subdomain of a small `U`. The translate of this subdomain by
  -- `a ∈ Γ` has the same orbit.
  obtain ⟨U, -, small, rfl⟩ := hS
  obtain ⟨a, ha, q, hq, rfl⟩ := hp
  obtain ⟨U', small', eq⟩ := exists_specialSubdomain_eq_smul size small hq reduced
  exact ⟨U', small', eq.ge (Set.smul_mem_smul_set hq), eq ▸ (Zariski.orbit_image ha).symm⟩

end PolarizedMixedDatum
