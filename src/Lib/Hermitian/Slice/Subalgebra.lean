import Lib.Hermitian.Bracket
import Lib.Hermitian.Datum.Hom

/-!
# Rational subalgebras normalised by a point of the domain

This file gives the Lie theory of the subalgebras that define weakly special subdomains. Let `y` be
a point of the hermitian symmetric domain of the datum `D`, seen as an element of `𝔤_ℝ`, and `U` a
rational subalgebra with `[y, U_ℝ] ⊆ U_ℝ`, that is, a sub-Hodge structure at `y`. The Cartan
involution `1 + 2 (ad y)²` preserves `U_ℝ`, so the Killing form is nondegenerate on `U`
(`IsNormalisedSubalgebra.nondegenerateOn_killing`). Projecting orthogonally to `U` then shows that
the normaliser of `U` is the sum of `U` and its centraliser
(`IsNormalisedSubalgebra.normalizer_eq_sup_centralizer`), and that `[a, y] ∈ U_ℝ` makes `a` the sum
of an element of `U` and one that commutes with `y` (`IsNormalisedSubalgebra.mem_sup_stabilizer`).
Intersections, centralisers, normalisers and ideals of subalgebras normalised by `y` are again
normalised by `y`. The rational elements that commute with `y` form the centraliser of its
Mumford–Tate algebra (`mem_stabilizer_iff`). The theory of slices (weakly special subdomains) in
`Lib.Hermitian.Slice.Basic` starts from here.
-/

open Matrix Submodule

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- The stabiliser of `y`: the centraliser of its Mumford–Tate algebra. It consists of the rational
elements that commute with `y` (`mem_stabilizer_iff`). For a point of the domain this is the
rational part of its isotropy algebra. -/
abbrev stabilizer (y : Fin n → ℝ) : Submodule ℚ (Fin n → ℚ) := (D.mumfordTateAlgebra y).centralizer

variable {D} {U V H : Submodule ℚ (Fin n → ℚ)} {x y z b : Fin n → ℝ} {a : Fin n → ℚ}

/-! ### The Mumford–Tate algebra and the stabiliser -/

/-- A point lies in the real span of its Mumford–Tate algebra. -/
theorem mem_realSpan_mumfordTateAlgebra : y ∈ (D.mumfordTateAlgebra y).realSpan :=
  Submodule.mem_piBaseChange_sInf.2 fun _ hU => hU.2

/-- The Mumford–Tate algebra is closed under brackets. -/
theorem isSubalgebra_mumfordTateAlgebra : (D.mumfordTateAlgebra y).IsSubalgebra :=
  isSubalgebra_sInf fun _ hU => hU.1

/-- The Mumford–Tate algebra of `y` lies in every rational subalgebra whose real span contains
`y`. -/
theorem mumfordTateAlgebra_le (hU : U.IsSubalgebra) (mem : y ∈ U.realSpan) :
    D.mumfordTateAlgebra y ≤ U :=
  sInf_le ⟨hU, mem⟩

/-- A rational subspace `U` commutes with the Mumford–Tate algebra of `y` if and only if `y` lies in
the real span of the centraliser of `U`. -/
theorem le_stabilizer_iff : U ≤ D.stabilizer y ↔ y ∈ U.centralizer.realSpan :=
  le_transporter_comm.trans ⟨fun le ↦ piBaseChange_mono le mem_realSpan_mumfordTateAlgebra,
    mumfordTateAlgebra_le isSubalgebra_centralizer⟩

/-- A rational element lies in the stabiliser of `y` if and only if it commutes with `y`. -/
theorem mem_stabilizer_iff : a ∈ D.stabilizer y ↔ ⁅y, (↑) ∘ a⁆ = 0 := by
  rw [← span_singleton_le_iff_mem, le_stabilizer_iff,
    LieLattice.mem_realSpan_centralizer_span_singleton_iff]

/-- If `U` lies in the stabiliser of `x`, then `x` commutes with the real span of `U`. -/
theorem lie_eq_zero_of_le_stabilizer (le : U ≤ D.stabilizer x) (hz : z ∈ U.realSpan) :
    ⁅x, z⁆ = 0 :=
  D.lie_eq_zero_of_le_centralizer le mem_realSpan_mumfordTateAlgebra hz

/-- The centraliser of `U` commutes with every point of the real span of `U`. -/
theorem centralizer_le_stabilizer (mem : y ∈ U.realSpan) : U.centralizer ≤ D.stabilizer y :=
  le_stabilizer_iff.2 (piBaseChange_mono le_centralizer_centralizer mem)

theorem isNormalisedSubalgebra_of_le_stabilizer (hy : y ∈ D.domain) (hU : U.IsSubalgebra)
    (le : U ≤ D.stabilizer y) : D.IsNormalisedSubalgebra U y :=
  ⟨hy, hU, fun _ hz => by simp [lie_eq_zero_of_le_stabilizer le hz]⟩

/-! ### Constructions of normalised subalgebras -/

/-- Every point of the domain normalises the zero subalgebra. -/
theorem isNormalisedSubalgebra_bot (hy : y ∈ D.domain) : D.IsNormalisedSubalgebra ⊥ y :=
  isNormalisedSubalgebra_of_le_stabilizer hy (by simp [IsSubalgebra]) bot_le

/-- Every point of the domain normalises the whole Lie algebra. -/
theorem isNormalisedSubalgebra_top (hy : y ∈ D.domain) : D.IsNormalisedSubalgebra ⊤ y :=
  ⟨hy, isSubalgebra_top, by simp⟩

/-- A point of the domain normalises every rational subalgebra whose real span contains it. -/
theorem isNormalisedSubalgebra_of_mem_realSpan (hy : y ∈ D.domain) (hU : U.IsSubalgebra)
    (mem : y ∈ U.realSpan) : D.IsNormalisedSubalgebra U y where
  mem := hy
  isSubalgebra := hU
  ad_mem := hU.piBaseChange ℝ y mem

/-- A point of the domain normalises each rational subalgebra that its Mumford–Tate
algebra normalises. -/
theorem IsNormalisedSubalgebra.of_mumfordTateAlgebra_le (hy : y ∈ D.domain) (hU : U.IsSubalgebra)
    (normal : D.mumfordTateAlgebra y ≤ U.normalizer) : D.IsNormalisedSubalgebra U y :=
  ⟨hy, hU, fun _ ↦ D.lie_mem_of_mem_piBaseChange normal mem_realSpan_mumfordTateAlgebra⟩

namespace IsNormalisedSubalgebra

variable (hU : D.IsNormalisedSubalgebra U y)
include hU

/-- If `y` normalises `U`, it lies in the real span of the rational normaliser of `U`. -/
theorem mem_realSpan_normalizer : y ∈ U.normalizer.realSpan :=
  D.transporter_piBaseChange.le hU.ad_mem

/-- Conversely, if `y` normalises `U`, so does the Mumford–Tate algebra of `y`. -/
theorem mumfordTateAlgebra_le_normalizer : D.mumfordTateAlgebra y ≤ U.normalizer :=
  mumfordTateAlgebra_le isSubalgebra_normalizer hU.mem_realSpan_normalizer

/-- If `y` normalises `U` and commutes with `V`, then it normalises `U + V`, provided this sum is a
subalgebra. -/
theorem sup_of_le_stabilizer (le : V ≤ D.stabilizer y) (sup : (U ⊔ V).IsSubalgebra) :
    D.IsNormalisedSubalgebra (U ⊔ V) y :=
  .of_mumfordTateAlgebra_le hU.mem sup fun _ ha ↦ mem_normalizer_sup
    (hU.mumfordTateAlgebra_le_normalizer ha)
    (centralizer_le_normalizer (le_transporter_comm.1 le ha))

/-- The intersection of two subalgebras normalised by `y` is normalised by `y`. -/
theorem inf (hV : D.IsNormalisedSubalgebra V y) : D.IsNormalisedSubalgebra (U ⊓ V) y :=
  .of_mumfordTateAlgebra_le hU.mem (hU.isSubalgebra.inf hV.isSubalgebra)
    (le_normalizer_inf hU.mumfordTateAlgebra_le_normalizer hV.mumfordTateAlgebra_le_normalizer)

/-- The centraliser of a subalgebra normalised by `y` is normalised by `y`. -/
theorem centralizer : D.IsNormalisedSubalgebra U.centralizer y :=
  .of_mumfordTateAlgebra_le hU.mem isSubalgebra_centralizer
    (hU.mumfordTateAlgebra_le_normalizer.trans normalizer_le_normalizer_centralizer)

/-- The normaliser of a subalgebra normalised by `y` is normalised by `y`. -/
theorem normalizer : D.IsNormalisedSubalgebra U.normalizer y :=
  isNormalisedSubalgebra_of_mem_realSpan hU.mem isSubalgebra_normalizer hU.mem_realSpan_normalizer

/-! ### The Killing form and the normaliser -/

/-- If `y` normalises `U`, the Cartan involution `θ = 1 + 2 (ad y)²` keeps `U_ℝ`. -/
theorem cartanInvolution_mulVec_mem (x) (hx : x ∈ U.realSpan) :
    D.cartanInvolution y *ᵥ x ∈ U.realSpan := by
  rw [D.cartanInvolution_mulVec_eq]
  exact add_mem hx (smul_mem _ 2 (hU.ad_mem _ (hU.ad_mem x hx)))

/-- If `y` normalises `U`, every vector orthogonal to `U` for the Killing form is orthogonal to `U`
for the Hodge form at `y`, which is positive definite. -/
theorem sharesOrthogonalComplement :
    (D.killing ℚ).SharesOrthogonalComplement (D.hodgeForm y) U := by
  -- The Hodge form is `B(-θ ·, ·)`, and `θ` keeps `U_ℝ`.
  have form_eq : D.hodgeForm y = (-D.cartanInvolution y)ᵀ * (D.killing ℚ).map (↑) := by
    rw [D.hodgeForm_eq_transpose_mul, ← Rat.coe_castHom, D.map_killing, transpose_neg, neg_mul]
  have stable : ∀ x ∈ U.realSpan, (-D.cartanInvolution y) *ᵥ x ∈ U.realSpan := by
    simpa [neg_mulVec] using hU.cartanInvolution_mulVec_mem
  exact (posDef_hodgeForm hU.mem).sharesOrthogonalComplement form_eq stable

/-- The Killing form of `𝔤` is nondegenerate on a subalgebra normalised by a point of the domain. -/
theorem nondegenerateOn_killing : (D.killing ℚ).NondegenerateOn U :=
  hU.sharesOrthogonalComplement.nondegenerateOn

/-- The Killing form of `𝔤_ℝ` is nondegenerate on the real span of a subalgebra normalised by a
point of the domain. -/
theorem nondegenerateOn_killing_realSpan : (D.killing ℝ).NondegenerateOn U.realSpan :=
  D.nondegenerateOn_piBaseChange hU.nondegenerateOn_killing ℝ

theorem le_normalizer : U ≤ U.normalizer := hU.isSubalgebra.le_normalizer

/-- The normaliser of a subalgebra `U` normalised by a point of the domain is the sum of `U` and its
centraliser. -/
theorem normalizer_eq_sup_centralizer : U.normalizer = U ⊔ U.centralizer :=
  D.normalizer_eq_sup_centralizer hU.nondegenerateOn_killing hU.isSubalgebra

/-- If `y` normalises `U`, then `y` is the sum of an element of `U_ℝ` and an element that
centralises `U`. -/
theorem exists_sub_mem_centralizer : ∃ u ∈ U.realSpan, y - u ∈ U.centralizer.realSpan := by
  obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.1 <| piBaseChange_sup.le <|
    piBaseChange_mono hU.normalizer_eq_sup_centralizer.le hU.mem_realSpan_normalizer
  exact ⟨u, hu, by simpa⟩

/-- If `y` normalises `U`, then `ad y` commutes with the orthogonal projection onto `U`. -/
theorem commute_ad_proj : Commute (D.ad ℝ y) ((D.proj U).map (algebraMap ℚ ℝ)) :=
  D.map_proj U ℝ ▸ D.commute_ad_proj hU.ad_mem

/-- If `y` normalises `U` and `[a, y] ∈ U_ℝ`, then `a` is the sum of an element of `U` and one that
commutes with `y`. -/
theorem mem_sup_stabilizer (mem : ⁅(↑) ∘ a, y⁆ ∈ U.realSpan) : a ∈ U ⊔ D.stabilizer y := by
  -- For the projection `π` onto `U` we have `[y, π a] = π [y, a] = [y, a]`.
  have real := hU.nondegenerateOn_killing_realSpan
  have same : ⁅y, (↑) ∘ (D.proj U *ᵥ a)⁆ = ⁅y, (↑) ∘ a⁆ :=
    calc _ = ⁅y, D.proj U.realSpan *ᵥ (↑) ∘ a⁆ := by
          rw [ratCast_comp_mulVec, ← D.map_proj]
          rfl
      _ = D.proj U.realSpan *ᵥ ⁅y, (↑) ∘ a⁆ := (D.orthogonalProj_ad_comm hU.ad_mem _).symm
      _ = _ := real.orthogonalProj_eq_self_iff.2 (lie_mem_comm.1 mem)
  refine mem_sup.2 ⟨D.proj U *ᵥ a, orthogonalProj_mem a, _, ?_, add_sub_cancel ..⟩
  simpa [mem_stabilizer_iff, Function.comp_def, ← Pi.sub_def, sub_eq_zero] using same.symm

/-- If `y` normalises `U` and lies in `V_ℝ`, an element that brackets `V` into `U` brackets `y` into
`U_ℝ`, so it is the sum of an element of `U` and one that commutes with `y`. -/
theorem transporter_le_sup_stabilizer (mem : y ∈ V.realSpan) :
    V.transporter U ≤ U ⊔ D.stabilizer y := fun _ ha ↦
  hU.mem_sup_stabilizer <|
    D.transporter_piBaseChange.ge (algebraMap_comp_mem_piBaseChange_iff.2 ha) y mem

/-! ### Ideals -/

/-- An ideal `V` of a subalgebra `U` normalised by `y` is normalised by `y`. -/
theorem of_isIdeal (ideal : V.IsIdeal U) : D.IsNormalisedSubalgebra V y :=
  -- The normaliser of `U`, the sum of `U` and its centraliser, normalises `V`.
  have normal : U.normalizer ≤ V.normalizer := hU.normalizer_eq_sup_centralizer.trans_le
    (sup_centralizer_le_normalizer ideal.normalizes ideal.le)
  .of_mumfordTateAlgebra_le hU.mem (ideal.le.trans ideal.normalizes)
    (hU.mumfordTateAlgebra_le_normalizer.trans normal)

end IsNormalisedSubalgebra

end HermitianDatum
