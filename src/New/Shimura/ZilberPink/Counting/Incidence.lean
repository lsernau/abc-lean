import Lib.AxSchanuel.OptimalPoint
import Lib.GeometryOfNumbers.SmallKernel
import New.Shimura.ZilberPink.Counting.TameMap

/-!
# Counting optimal points in a period domain

This file has the main theorem of the count in the Pila–Zannier method, for pure and mixed Shimura
varieties; `OptimalPoints` and `New.Mixed.Counting.Points` apply it. Let `𝒳` be a period domain in
`𝔤`, with Hodge cocharacter `μ x` and filtration step `F⁰` at `x`, and `V` a closed set of degree
`δ` in a projective model `Q` of a quotient of `𝒳`. A point of `V` is *optimal* if each larger
subvariety of `V` through it has larger codimension in its special closure. A subalgebra `K ⊆ 𝔤_ℂ`
*cuts out the hull* of `x`, the least special subvariety through it, if `μ x ∈ K` and `K` lies in
a rational subalgebra whose subdomain is no larger than the hull
(`CutsOutSubdomain`). The Mumford–Tate algebra of `x` does; other `K` are allowed because they may
have smaller height.

Main result (`imageCount_le_of_cutsOutSubdomain`): let `Q` satisfy the hypotheses of the Ax–Schanuel
theorem (`IsModerateEmbedding`), let the special subvarieties come from rational subalgebras
(`HasSpecialSubdomains`), and let `μ x` be a polynomial of degree at most three in `x`. Then in a
set over which `Q` is tame (`IsTameOn`), such as a Siegel set, at most `δ ^ O(1)` optimal points of
`V` have such a `K = h⁻¹ U_ℂ`, with `h` a fixed linear map and `U` rational of logarithmic height
`δ ^ O(1)`. Write `U` as the kernel of an integral matrix `w`, and put `N v = v h` for a variable
matrix `v`, so that `K = ker (N w)`. Let `r` be the rank of `N w` on `F⁰`. Call `v` and `x`
*incident* (`IsIncident`) if `N v` kills `μ x` and has rank at most `r` on `F⁰` at `x`, a polynomial
condition. By Ax–Schanuel an optimal point cannot move while `v` runs on an algebraic curve
(`IsConfinedTo`), so the count of `SemiRational` of points incident with an integral `w` applies.

For a CM point `τ` of the upper half plane, `a τ² + b τ + c = 0`, take `h = id` and for `K` the
torus, the line through `!![-b, -2 c; 2 a, b]` in `𝔰𝔩₂`. The step `F⁰` at `x` is the Borel
subalgebra that fixes `x`, of dimension `2`. So `r = 1`, and `w` has rank `1` on `F⁰` at `x` only if
`K ⊆ F⁰`, that is, `x = τ`.

Reference: Daw, Ren, Applications of the hyperbolic Ax-Schanuel conjecture, 2017, Thm 9.1 and proof
of Thm 14.2 (small power of T, ineffective).
-/

open Cocharacter Complex Filter Khovanskii Matrix MvPolynomial Set Topology

namespace PeriodDomain

variable {𝔤 : LieBasis} {A Λ ι : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Fintype Λ] [Fintype ι]
  {X : Set A} {𝒳 : PeriodDomain 𝔤 X}

/-- Incidence is a polynomial system, as point counting needs. Let the matrix `N v` have degree at
most one in a parameter `v`, and the cocharacter `μ x` degree at most three in the point `x` (it is
linear in the pure case, cubic in the mixed case). The condition that `N v` kills `μ x` and has rank
at most `r` on `F⁰` (`IsIncident`) is a system of degree `4 (r + 1)`: the vector `N μ` and the
minors of size `r + 1` of `N (ad μ + 1)` vanish. -/
theorem exists_isIncident_iff [FiniteDimensional ℝ A] {N : (Λ → ℝ) → Matrix ι 𝔤.ι ℂ}
    (linear : IsPoly ∅ 1 N) (cubic : IsPoly ∅ 3 𝒳.μ) (r : ℕ) :
    ∃ R : (Λ → ℝ) × A → (ι → ℂ) × ((Fin (r + 1) → ι) → (Fin (r + 1) → 𝔤.ι) → ℂ),
      IsPoly ∅ ((r + 1) * 4) R ∧ ∀ z, R z = 0 ↔ 𝒳.IsIncident r (N z.1) z.2 := by
  -- The step `F⁰` is the image of `ad μ + 1`, so the rank is that of a matrix `M` of degree four.
  have pair : IsPoly ∅ 1 fun z : (Λ → ℝ) × A => z := isPoly_linear .id
  have hN := linear.comp_of_empty pair.fst
  have hμ := cubic.comp_of_empty pair.snd
  let M (z : _ × A) := N z.1 * (𝔤.adjoint (𝒳.μ z.2) + 1)
  have hM : IsPoly ∅ (1 + 3) M := hN.matrix_mul
    ((hμ.map ((LinearMap.toMatrix'.toLinearMap ∘ₗ 𝔤.lie).restrictScalars ℝ)).add (.const 1))
  let minor (z) (i : Fin (r + 1) → ι) (j : Fin (r + 1) → 𝔤.ι) := ((M z).submatrix i j).det
  have rank_iff (z) : minor z = 0 ↔ (N z.1).rankOn (filtrationZero (𝒳.μ z.2)) ≤ r := by
    rw [filtrationZero_eq_range, rankOn_range]
    exact Matrix.ext_iff.symm.trans rank_le_iff_forall_det_eq_zero.symm
  -- The equations are the vector `N μ` and these minors.
  have minor_poly (i j) : IsPoly ∅ ((r + 1) * 4) (minor · i j) := by
    simpa using! IsPolyIn.det
      (isPolyIn_matrix_iff.2 fun a b => isPolyIn_matrix_iff.1 hM (i a) (j b))
  have system : IsPoly ∅ ((r + 1) * 4) fun z => (N z.1 *ᵥ 𝒳.μ z.2, minor z) :=
    .prodMk ((hN.bilinear hμ (mulVecBilin ℝ ℝ)).mono
      (by omega)) (isPolyIn_matrix_iff.2 minor_poly)
  exact ⟨_, system, fun z => by rw [Prod.mk_eq_zero, rank_iff, IsIncident]⟩

/-- Let `U ⊆ ℚ ^ ι`, with `#ι ≤ σ.dim s`, be spanned by integral vectors with entries at most
`2 ^ σ s`, and let `h` be a linear map. Then `h⁻¹ U_ℂ` is the kernel of `w h`, for an integral
matrix `w` with entries at most `2 ^ σ (s + 3)`. -/
theorem exists_ker_mul_eq_comap [DecidableEq 𝔤.ι] {σ : GrowthScale} {s : ℕ}
    (rows : Fintype.card ι ≤ σ.dim s) (h : (𝔤.ι → ℂ) →ₗ[ℂ] ι → ℂ) {U : Submodule ℚ (ι → ℚ)}
    (spanned : U.SpanSizeLE (σ.expSameDim s)) : ∃ w : ι × ι → ℤ, ‖w‖ ≤ 2 ^ σ (s + 3) ∧
      ((of fun i j => (w (i, j) : ℂ)) * h.toMatrix').mulVecLin.ker = U.complexSpan.comap h := by
  -- Write `U` as the kernel of an integral matrix `B`.
  obtain ⟨B, B_le : ∀ i j, (B i j).natAbs ≤ 2 ^ σ (s + 3), rfl⟩ := spanned.exists_ker_eq rows
  refine ⟨fun i => B i.1 i.2, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (Int.natAbs_le_iff_abs_cast_le.1 (B_le i.1 i.2)).trans (by simp), ?_⟩
  rw [mulVecLin_mul, LinearMap.ker_comp]
  simp [Submodule.piBaseChange_ker, ← toLin'_apply' h.toMatrix']
  rfl

-- The standing hypotheses. By `embeds`, `Q` embeds the quotient of `𝒳` by `Γ`, which acts on `𝔤`
-- through `π`, and satisfies the hypotheses of the Ax–Schanuel theorem. By `geometry`, the special
-- subvarieties of `G` come from rational subalgebras, as on a Shimura variety.
variable {Q : QuasiProjectiveModel A} {𝒳 : PeriodDomain 𝔤 Q.carrier} {G : Q.SpecialStructure}
  {V : Set A} {p : A} {Γ : Type} [Group Γ] [MulAction Γ Q.carrier] {π : Γ →* _}
  (embeds : 𝒳.IsModerateEmbedding Q π) (geometry : 𝒳.HasSpecialSubdomains G)
include embeds geometry

/-- **An optimal point cannot move with the parameter.** Let `p` be an optimal point of `V`, let
`N v` be a matrix of polynomials in a parameter `v`, and let `w` be a parameter such that the
kernel of `N w` cuts out the hull of `p` (the least special subvariety through it) and `N w` has
rank `r` on the step `F⁰` of the Hodge filtration. Call `(v, x)` incident if `N v` kills `μ x` and
has rank at most `r` on `F⁰` at `x`. If every neighbourhood of `(w, p)` has uncountably many
incident pairs `(v, x)` with `x ∈ V` and `v` on a given algebraic curve, then infinitely many `v` on
the curve are incident with `p` itself. This is the hypothesis `IsConfinedTo` of the Pila–Wilkie
count, for the set of incident pairs with the parameter `v`. By Ax–Schanuel the points `x` of
infinitely many pairs lie on a weakly special subdomain through `p`. Its Zariski closure holds a
subvariety of `V` through `p` whose defect is at most that of `p`; by optimality these `x` equal
`p`. -/
theorem isConfinedTo_of_isOptimalPoint (hV : Q.IsClosed V) (optimal : G.IsOptimalPoint V p)
    {d} {N : (Λ → ℝ) → Matrix ι 𝔤.ι ℂ} (poly : IsPoly ∅ d N) {w}
    (cuts : 𝒳.CutsOutSubdomain p (N w).mulVecLin.ker (G.hullDim p))
    {r} (hr : (N w).rankOn (filtrationZero (𝒳.μ p)) = r) :
    IsConfinedTo (.fst ..) {z | z.2 ∈ V ∧ 𝒳.IsIncident r (N z.1) z.2} (w, p)
      fun () => {v | 𝒳.IsIncident r (N v) p} := by
  -- Let every neighbourhood of `(w, p)` hold uncountably many incident pairs over a curve. To show:
  -- infinitely many have `x = p`.
  refine ⟨⟨(), cuts.mem, hr.le⟩, fun C curve many => ⟨(), ?_⟩⟩
  suffices ((·, p) '' ({v | 𝒳.IsIncident r (N v) p} ∩ C)).Infinite from this.of_image
  -- Near the optimal point `p` no other point of `V` has its coordinate in the kernel `K`.
  set K := (N w).mulVecLin.ker
  have isolated : ∀ᶠ x in 𝓝 p, x ∈ V → 𝒳.coord p x ∈ K → x = p :=
    geometry.eventually_eq_of_coord_mem optimal cuts embeds.toIsLocalEmbedding hV
  -- Let `B` be the set of incident pairs over the curve whose point is that near to `p`.
  let B := {z : _ × A | (z.2 ∈ V ∧ z.1 ∈ C) ∧ 𝒳.IsIncident r (N z.1) z.2 ∧
    (𝒳.coord p z.2 ∈ K → z.2 = p)}
  have many_B : ∃ᶠ z in 𝓝 (w, p) ⊓ cocountable, z ∈ B :=
    (many.and_eventually (mem_inf_of_left (continuousAt_snd isolated))).mono
      fun _ ⟨⟨⟨in_V, incident⟩, root⟩, near⟩ => ⟨⟨in_V, root⟩, incident, near in_V⟩
  -- By Ax–Schanuel infinitely many pairs lie over a slice under a subvariety `W`.
  obtain ⟨W, U, lies : 𝒳.LiesOverSlice Q V W U p K,
      infinite : {z ∈ B | z.2 ∈ 𝒳.slice U p}.Infinite⟩ :=
    embeds.axSchanuel hV curve (hV.subset optimal.mem) many_B (subset := fun _ hz => hz.1) poly
      (incident := fun _ hz => hr ▸ hz.2.1) (kernel := rfl) (μ_mem := cuts.mem)
      (hK := cuts.isSubalgebra) isolated
  -- As `p` is optimal, the slice has its coordinates in `K`. So these pairs have `x = p`.
  have coord_mem (x) (on : x ∈ 𝒳.slice U p) : 𝒳.coord p x ∈ K :=
    geometry.coord_mem_of_liesOverSlice optimal cuts lies le_rfl on
  refine infinite.mono ?_
  rintro ⟨v, x⟩ ⟨⟨⟨-, root⟩, incident, near⟩, on⟩
  obtain rfl : x = p := near (coord_mem x on)
  exact ⟨v, ⟨incident, root⟩, rfl⟩

/-- **Few optimal points of bounded complexity.** A variety of degree `δ` has `δ ^ O(1)` optimal
points in a set `𝔉` whose hull is cut out in logarithmic height `δ ^ O(1)`. The bounds are terms of
a `GrowthScale` `σ`: `σ s` stands for `δ ^ O(1)`, `σ.dim s` bounds numbers of variables, and
`σ s ^ σ.dim s ≤ σ (s + 1)`. Let `V` have equations of degree `σ s`, let `Q` be tame over `𝔉`
(`IsTameOn`) of degree `σ s` and format (bound on the variables) `σ.dim s`, and let the cocharacter
`𝒳.μ x` have degree at most three in the point `x`. For the family `G` of special subvarieties,
consider the optimal points `x` of `V` in `𝔉` at which `h⁻¹ U_ℂ` cuts out the hull, for a subspace
`U ⊆ ℚ ^ ι` spanned by integral vectors with entries at most `2 ^ σ s`. If each point of a set `C`
has the same image in projective space as one of them, `C` has at most `σ (s + 60)` images. The
linear map `h` is fixed. It is the identity in the pure case; for a mixed Shimura variety it may
map `𝔤` to a product, where `U` defines a correspondence with one fixed end. The index set `ι` has
at most `σ.dim s` members, and by `hσ`, `2 ^ σ.dim t ≤ σ.dim (t + 1)` for all `t`. The numeral
`60` only counts polynomial losses and is not sharp. -/
theorem imageCount_le_of_cutsOutSubdomain [FiniteDimensional ℝ A] (cubic : IsPoly ∅ 3 𝒳.μ)
    {σ : GrowthScale} {s : ℕ} (hσ : σ.DimAbsorbs (2 ^ ·)) (rows : Fintype.card ι ≤ σ.dim s)
    {𝔉} (tame : IsTameOn (σ s) (σ.dim s) Q.coords 𝔉 Q.carrier) (hV : Q.IsCutOut univ (σ s) V)
    (h : (𝔤.ι → ℂ) →ₗ[ℂ] ι → ℂ) {C : Set A}
    (cover : ∀ p ∈ C, ∃ x, (x ∈ 𝔉 ∧ G.IsOptimalPoint V x ∧ ∃ U : Submodule ℚ (ι → ℚ),
      U.SpanSizeLE (σ.expSameDim s) ∧
        𝒳.CutsOutSubdomain x (U.complexSpan.comap h) (G.hullDim x)) ∧
      Proportional (Q.coords p) (Q.coords x)) :
    Q.imageCount C ≤ σ (s + 60) := by
  -- It is enough to count a finite set `S` of such points `x`.
  refine Q.imageCount_le_of_forall_card_le (W := {x | _}) cover fun S hS => ?_
  -- Each point of `S` is incident with a small integral parameter `w`. For a fixed rank, incidence
  -- is one polynomial system, and an optimal point cannot move with the parameter; so the
  -- Pila–Wilkie count applies. Its data all have level `s + 10`, and it adds `43` levels.
  choose! in_𝔉 optimal U spanned cuts using fun x (hx : x ∈ S) => hS hx
  -- The subspace `h⁻¹ U` at `x` is the kernel of `N w = w h`, for an integral parameter `w = w x`.
  let N (v : ι × ι → ℝ) := (of fun i j => (v (i, j) : ℂ)) * h.toMatrix'
  choose! w w_le kernel using fun x hx => exists_ker_mul_eq_comap rows h (spanned x hx)
  have linear : IsPoly ∅ 1 N := .matrix_mul (e := 0) (isPolyIn_matrix_iff.2 fun i j =>
    (isPolyIn_pi_iff.1 (isPoly_linear .id) (i, j)).map ofRealAm.toLinearMap) (IsPolyIn.const _)
  -- The rank of `N w` on `F⁰` is at most the number of rows. So it is enough to count the set `P`
  -- of the points with a given rank `r`.
  let rank (x) := (N (Int.cast ∘ w x)).rankOn (filtrationZero (𝒳.μ x))
  have rank_le (x) : rank x ≤ σ.dim s := (Submodule.finrank_le _).trans (by simpa)
  suffices ∀ r ∈ Finset.Iic (σ.dim s), {x ∈ S | rank x = r}.card ≤ σ (s + 10 + 43) by
    grw [Finset.card_le_mul_card_image_of_maps_to (by simp [rank_le]) _ this, Nat.card_Iic]
    small
  intro r r_le
  set P := {x ∈ S | rank x = r}
  choose mem rank_eq using fun x (hx : x ∈ P) => Finset.mem_filter.1 hx
  -- For this rank, incidence is a system `R = 0`.
  obtain ⟨R, poly : IsPoly ∅ ((r + 1) * 4) R,
      zero_iff : ∀ z, R z = 0 ↔ 𝒳.IsIncident r (N z.1) z.2⟩ := exists_isIncident_iff linear cubic r
  -- The set `P` lies in the part of `V` in `𝔉`, so it is a tame limit in `V`.
  have limit : IsTameLimit (σ (s + 10)) (σ.dim (s + 10)) P V :=
    ((hV.isTameLimit tame).mono (by small) (by small)).of_subset
      (fun x hx => ⟨(optimal x (mem x hx)).mem, in_𝔉 x (mem x hx)⟩) subset_rfl
  -- By Ax–Schanuel, an optimal point cannot move with the parameter.
  have confined (x) (hx : x ∈ P) : IsConfinedTo (.fst ..) {z | z.2 ∈ V ∧ R z = 0}
      (Int.cast ∘ w x, x) fun () => {v | R (v, x) = 0} := by
    simpa only [zero_iff] using! isConfinedTo_of_isOptimalPoint embeds geometry hV.isClosed
      (optimal x (mem x hx)) linear (kernel x (mem x hx) ▸ cuts x (mem x hx)) (rank_eq x hx)
  -- So the count applies, as the parameters are few and small.
  have card : Fintype.card (ι × ι) ≤ σ.dim (s + 10) := by simpa using by small [hσ]
  exact limit.card_le_of_isConfinedTo hσ (poly.mono (by small [Finset.mem_Iic.1 r_le])) card
    (fun x hx => (w_le x (mem x hx)).trans (mod_cast by small)) confined

end PeriodDomain
