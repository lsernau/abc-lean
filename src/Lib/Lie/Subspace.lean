import Mathlib

/-!
# Brackets, centralisers and normalisers of subspaces

This file defines brackets, centralisers and normalisers for arbitrary submodules `U`, `V`, `W` of a
Lie algebra `𝔤` over a commutative ring `R`; they need not be subalgebras or ideals.

The bracket `⁅U, V⁆` is the span of the brackets of elements. The transporter `U.transporter W`
consists of the `a` with `[a, U] ⊆ W`; the centraliser is the case `W = 0` and the normaliser the
case `W = U`. A submodule `V` lies in the transporter if and only if `⁅V, U⁆ ≤ W`
(`Submodule.le_transporter`). By the Jacobi identity, an element that normalises `U` and `W`
normalises their transporter (`Submodule.le_normalizer_transporter`), so centralisers and
normalisers are subalgebras. `Lib.Hermitian.Basic` and the files above it apply this to Lie algebra
structures on `Rⁿ`.
-/

variable {R 𝔤 : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤] {U U' V V' W : Submodule R 𝔤}
  {a b c x : 𝔤}

/-- The bracket `[a, b]` vanishes if and only if `[b, a]` does. -/
theorem lie_eq_zero_comm : ⁅a, b⁆ = 0 ↔ ⁅b, a⁆ = 0 := by
  rw [← lie_skew, neg_eq_zero]

namespace Submodule

/-- A submodule contains `[a, b]` if and only if it contains `[b, a]`. -/
theorem lie_mem_comm : ⁅a, b⁆ ∈ W ↔ ⁅b, a⁆ ∈ W := by
  rw [← lie_skew, neg_mem_iff]

/-- The span of the brackets of two subspaces. -/
instance : Bracket (Submodule R 𝔤) (Submodule R 𝔤) := ⟨map₂ (LieAlgebra.ad R 𝔤)⟩

/-- `[U, V] ⊆ W` if and only if `[a, b] ∈ W` for all `a ∈ U` and `b ∈ V`. -/
theorem lie_le_iff : ⁅U, V⁆ ≤ W ↔ ∀ a ∈ U, ∀ b ∈ V, ⁅a, b⁆ ∈ W := map₂_le

theorem lie_eq_span : ⁅U, V⁆ = span R (Set.image2 (⁅·, ·⁆) (U : Set 𝔤) V) :=
  map₂_eq_span_image2 ..

theorem lie_mem_lie (ha : a ∈ U) (hb : b ∈ V) : ⁅a, b⁆ ∈ ⁅U, V⁆ := apply_mem_map₂ _ ha hb

/-- If `[S, T] ⊆ W` for two sets, then the same holds for their spans. -/
theorem lie_mem_of_mem_span {S T : Set 𝔤} (ha : a ∈ span R S) (hb : b ∈ span R T)
    (mem : ∀ a ∈ S, ∀ b ∈ T, ⁅a, b⁆ ∈ W) : ⁅a, b⁆ ∈ W :=
  LinearMap.BilinMap.apply_apply_mem_of_mem_span W S T (LieAlgebra.ad R 𝔤) mem a b ha hb

@[gcongr] theorem lie_mono (hU : U ≤ U') (hV : V ≤ V') : ⁅U, V⁆ ≤ ⁅U', V'⁆ := map₂_le_map₂ hU hV

/-- If `[[a, U], U] ⊆ W`, then `[a, [U, U]] ⊆ W`, by Leibniz's rule. -/
theorem lie_mem_of_mem_bracket (mem : ∀ b ∈ U, ∀ c ∈ U, ⁅⁅a, b⁆, c⁆ ∈ W) (hx : x ∈ ⁅U, U⁆) :
    ⁅a, x⁆ ∈ W := by
  refine (lie_le_iff (W := W.comap (LieAlgebra.ad R 𝔤 a))).2 (fun b hb c hc ↦ ?_) hx
  show ⁅a, ⁅b, c⁆⁆ ∈ W
  rw [leibniz_lie]
  exact add_mem (mem b hb c hc) (lie_mem_comm.1 (mem c hc b hb))

/-- If a linear map `f` preserves the brackets of `U` with `V`, then `f [U, V] = [f U, f V]`. -/
theorem map_bracket {𝔥 : Type*} [LieRing 𝔥] [LieAlgebra R 𝔥] {f : 𝔤 →ₗ[R] 𝔥}
    (hom : ∀ a ∈ U, ∀ b ∈ V, f ⁅a, b⁆ = ⁅f a, f b⁆) : ⁅U, V⁆.map f = ⁅U.map f, V.map f⁆ := by
  simp only [lie_eq_span, map_span, map_coe, Set.image_image2, Set.image2_image_left,
    Set.image2_image_right, Set.image2_congr hom]

variable (U W) in
/-- The transporter of `U` into `W`: the submodule of the elements `a` with `[a, U] ⊆ W`. It
generalises the centraliser and the normaliser. -/
def transporter : Submodule R 𝔤 where
  carrier := {a | ∀ x ∈ U, ⁅a, x⁆ ∈ W}
  add_mem' ha hb x hx := by simpa using add_mem (ha x hx) (hb x hx)
  zero_mem' := by simp
  smul_mem' t _ ha x hx := by simpa using smul_mem W t (ha x hx)

variable (U) in
/-- The centraliser: the elements that commute with `U`. -/
abbrev centralizer : Submodule R 𝔤 := U.transporter ⊥

variable (U) in
/-- The normaliser: the elements `a` with `[a, U] ⊆ U`. So `V ≤ U.normalizer` says that `U` is
stable under `ad V`. -/
abbrev normalizer : Submodule R 𝔤 := U.transporter U

variable (U) in
/-- The submodule `U` is a Lie subalgebra: it is closed under the bracket. -/
def IsSubalgebra : Prop := ∀ a ∈ U, ∀ b ∈ U, ⁅a, b⁆ ∈ U

/-- The submodule `V` is an ideal of `U`, by default of the whole algebra: `V ⊆ U` and
`[U, V] ⊆ V`. -/
@[mk_iff] structure IsIdeal (V : Submodule R 𝔤) (U : Submodule R 𝔤 := ⊤) : Prop where
  le : V ≤ U
  /-- `[U, V] ⊆ V`. -/
  normalizes : U ≤ V.normalizer

theorem mem_transporter : a ∈ U.transporter W ↔ ∀ x ∈ U, ⁅x, a⁆ ∈ W :=
  forall₂_congr fun _ _ ↦ lie_mem_comm

theorem mem_transporter' : a ∈ U.transporter W ↔ ∀ x ∈ U, ⁅a, x⁆ ∈ W := .rfl

theorem mem_centralizer_iff : a ∈ U.centralizer ↔ ∀ x ∈ U, ⁅x, a⁆ = 0 := mem_transporter

theorem mem_centralizer_iff' : a ∈ U.centralizer ↔ ∀ x ∈ U, ⁅a, x⁆ = 0 := .rfl

/-- `V` lies in the transporter of `U` into `W` if and only if `[V, U] ⊆ W`. -/
theorem le_transporter : V ≤ U.transporter W ↔ ⁅V, U⁆ ≤ W := lie_le_iff.symm

/-- `[V, U] ⊆ W` if and only if `[U, V] ⊆ W`, in terms of transporters. -/
theorem le_transporter_comm : V ≤ U.transporter W ↔ U ≤ V.transporter W :=
  ⟨fun le _ ha _ hb ↦ lie_mem_comm.1 (le hb _ ha), fun le _ ha _ hb ↦ lie_mem_comm.1 (le hb _ ha)⟩

/-- The transporter of `U` into `V` grows when `U` shrinks and `V` grows. -/
@[gcongr] theorem transporter_mono (hU : U' ≤ U) (hV : V ≤ V') :
    U.transporter V ≤ U'.transporter V' :=
  fun _ ha x hx ↦ hV (ha x (hU hx))

/-- Let a semilinear map `f` preserve brackets. If `[f a, U] ⊆ W`, then `[a, f⁻¹ U] ⊆ f⁻¹ W`. -/
theorem comap_transporter_le {S 𝔥 : Type*} [CommRing S] [LieRing 𝔥] [LieAlgebra S 𝔥] {σ : R →+* S}
    {f : 𝔤 →ₛₗ[σ] 𝔥} (hom : ∀ a b, f ⁅a, b⁆ = ⁅f a, f b⁆) {U W : Submodule S 𝔥} :
    (U.transporter W).comap f ≤ (U.comap f).transporter (W.comap f) :=
  fun a ha x hx ↦ mem_comap.2 (hom a x ▸ ha _ hx)

open Pointwise in
/-- An automorphism `g` maps the transporter of `U` into `W` onto that of `g U` into `g W`. -/
theorem smul_transporter {G : Type*} [Group G] [DistribMulAction G 𝔤] [SMulCommClass G R 𝔤] {g : G}
    (hom : ∀ a b : 𝔤, g • ⁅a, b⁆ = ⁅g • a, g • b⁆) :
    g • U.transporter W = (g • U).transporter (g • W) := by
  -- Each vector is some `g a`, and `[g a, g x] = g [a, x]`.
  ext a
  obtain ⟨a, rfl⟩ := MulAction.surjective g a
  simp [mem_transporter', mem_smul_pointwise_iff_exists, ← hom]

/-- A larger subspace has a smaller centraliser. -/
theorem centralizer_antitone : Antitone (centralizer : Submodule R 𝔤 → _) :=
  fun _ _ le ↦ transporter_mono le le_rfl

/-- The centraliser of a sum is the intersection of the centralisers. -/
theorem centralizer_sup : (U ⊔ V).centralizer = U.centralizer ⊓ V.centralizer :=
  eq_of_forall_le_iff fun _ ↦ by simp only [le_inf_iff, le_transporter_comm (V := _), sup_le_iff]

/-- A submodule lies in its double centraliser. -/
theorem le_centralizer_centralizer : U ≤ U.centralizer.centralizer := le_transporter_comm.1 le_rfl

theorem centralizer_le_normalizer : U.centralizer ≤ U.normalizer := transporter_mono le_rfl bot_le

/-- If `a` and `b` have the same brackets with `V ⊇ U` and `[b, U] ⊆ W`, then `[a, U] ⊆ W`. -/
theorem mem_transporter_of_sub_mem_centralizer (acts : a - b ∈ V.centralizer) (le : U ≤ V)
    (hb : b ∈ U.transporter W) : a ∈ U.transporter W :=
  (sub_mem_iff_left _ hb).1 (transporter_mono le bot_le acts)

/-- `a` centralises `U` if and only if `U` centralises the span of `a`. -/
theorem mem_centralizer_iff_le_centralizer_span : a ∈ U.centralizer ↔ U ≤ (R ∙ a).centralizer := by
  rw [le_transporter_comm, span_singleton_le_iff_mem]

/-- `a` centralises the span of `c` if and only if `[a, c] = 0`. -/
theorem mem_centralizer_span_singleton_iff : a ∈ (R ∙ c).centralizer ↔ ⁅a, c⁆ = 0 :=
  -- The left side says that the span of `c` lies in the kernel of `ad a`.
  span_singleton_le_iff_mem c (LieAlgebra.ad R 𝔤 a).ker

/-- If `a - b` centralises `U`, then `[a, x] = [b, x]` for all `x ∈ U`. -/
theorem lie_eq_of_sub_mem_centralizer (central : a - b ∈ U.centralizer) (hx : x ∈ U) :
    ⁅a, x⁆ = ⁅b, x⁆ := by
  simpa [sub_eq_zero] using central x hx

/-- What normalises `U` and `W` normalises the transporter of `U` into `W`. -/
theorem le_normalizer_transporter (hU : V ≤ U.normalizer) (hW : V ≤ W.normalizer) :
    V ≤ (U.transporter W).normalizer :=
  fun a ha b hb x hx ↦ lie_lie a b x ▸ sub_mem (hW ha _ (hb x hx)) (hb _ (hU ha x hx))

/-- What normalises a submodule normalises its centraliser. -/
theorem normalizer_le_normalizer_centralizer : U.normalizer ≤ U.centralizer.normalizer :=
  le_normalizer_transporter le_rfl fun _ _ ↦ by simp [mem_transporter]

theorem lie_mem_centralizer (hU : a ∈ U.normalizer) (hb : b ∈ U.centralizer) :
    ⁅a, b⁆ ∈ U.centralizer :=
  normalizer_le_normalizer_centralizer hU b hb

/-- What normalises two submodules normalises their intersection. -/
theorem le_normalizer_inf (hU : W ≤ U.normalizer) (hV : W ≤ V.normalizer) :
    W ≤ (U ⊓ V).normalizer :=
  fun _ ha x hx ↦ ⟨hU ha x hx.1, hV ha x hx.2⟩

/-- What normalises two submodules normalises their sum. -/
theorem mem_normalizer_sup (hU : a ∈ U.normalizer) (hV : a ∈ V.normalizer) :
    a ∈ (U ⊔ V).normalizer :=
  (forall_mem_sup ..).2 fun b hb c hc ↦ lie_add a b c ▸ add_mem_sup (hU b hb) (hV c hc)

/-- If `W` normalises a subspace `V` of `U`, so does the sum of `W` and the centraliser of `U`. -/
theorem sup_centralizer_le_normalizer (normalizes : W ≤ V.normalizer) (le : V ≤ U) :
    W ⊔ U.centralizer ≤ V.normalizer :=
  sup_le normalizes (transporter_mono le bot_le)

/-! ### Subalgebras -/

theorem isSubalgebra_top : (⊤ : Submodule R 𝔤).IsSubalgebra := fun _ _ _ _ ↦ trivial

theorem IsSubalgebra.le_normalizer (hU : U.IsSubalgebra) : U ≤ U.normalizer := hU

theorem IsSubalgebra.inf (hU : U.IsSubalgebra) (hV : V.IsSubalgebra) : (U ⊓ V).IsSubalgebra :=
  fun a ha b hb ↦ ⟨hU a ha.1 b hb.1, hV a ha.2 b hb.2⟩

/-- An intersection of subalgebras is a subalgebra. -/
theorem isSubalgebra_sInf {𝒰 : Set (Submodule R 𝔤)} (h𝒰 : ∀ U ∈ 𝒰, U.IsSubalgebra) :
    (sInf 𝒰).IsSubalgebra :=
  fun a ha b hb ↦ mem_sInf.2 fun U hU ↦ h𝒰 U hU a (sInf_le hU ha) b (sInf_le hU hb)

/-- The sum of two subalgebras is a subalgebra if one normalises the other. -/
theorem IsSubalgebra.sup_of_le_normalizer (hU : U.IsSubalgebra) (hV : V.IsSubalgebra)
    (le : V ≤ U.normalizer) : (U ⊔ V).IsSubalgebra :=
  -- The sum normalises `U`, so `U` normalises the sum. So does `V`.
  have left : U ≤ (U ⊔ V).normalizer := le_transporter_comm.1 <|
    (sup_le hU.le_normalizer le).trans (transporter_mono le_rfl le_sup_left)
  sup_le left fun v hv ↦ mem_normalizer_sup (le hv) (hV v hv)

theorem isSubalgebra_centralizer : U.centralizer.IsSubalgebra :=
  centralizer_le_normalizer.trans normalizer_le_normalizer_centralizer

theorem isSubalgebra_normalizer : U.normalizer.IsSubalgebra :=
  le_normalizer_transporter le_rfl le_rfl

theorem isIdeal_top : (⊤ : Submodule R 𝔤).IsIdeal := ⟨le_rfl, isSubalgebra_top⟩

theorem IsIdeal.isSubalgebra (hV : V.IsIdeal U) : V.IsSubalgebra := hV.le.trans hV.normalizes

/-- Every element normalises an ideal of the whole algebra. -/
theorem IsIdeal.mem_normalizer (hV : V.IsIdeal) (a : 𝔤) : a ∈ V.normalizer := hV.normalizes trivial

/-- A submodule that is stable under `ad U` meets the subalgebra `U` in an ideal. -/
theorem IsSubalgebra.isIdeal_inf (hU : U.IsSubalgebra) (stable : U ≤ W.normalizer) :
    (U ⊓ W).IsIdeal U :=
  ⟨inf_le_left, le_normalizer_inf hU stable⟩

/-- The derived algebra `[U, U]` is an ideal of the subalgebra `U`. -/
theorem IsSubalgebra.isIdeal_lie (hU : U.IsSubalgebra) : IsIdeal ⁅U, U⁆ U :=
  ⟨lie_le_iff.2 hU, fun _ ha _ hb ↦ lie_mem_lie ha (lie_le_iff.2 hU hb)⟩

/-- A subalgebra, as a `LieSubalgebra` of Mathlib. -/
def IsSubalgebra.toLieSubalgebra (hU : U.IsSubalgebra) : LieSubalgebra R 𝔤 :=
  { U with lie_mem' ha hb := hU _ ha _ hb }

end Submodule
