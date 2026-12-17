import UnitalAlgebras3.Section2_2

/-!
# Section 2.3 of *Classification of 3-dimensional unital algebras*: the case `D`

Formalization of **Proposition 9** of the paper by M. Eraliyeva and I. Kaygorodov.

The algebras of the list are `𝒜[ξ] = withXi E 𝒜 ξ` (Definition 1) with `ξ = (ξ₀, ξ₁, ξ₂)` the
coordinates in `e₁, e₂, e₃`; they are collected in the type `PropD`.

* `proposition9_existence`: a 3-dimensional unital algebra whose canonical non-unital kernel has
  type `D` is isomorphic to one of the listed algebras (uses the cited existence part of
  Theorem 5, the hypothesis `Theorem5Existence`).
* `proposition9_type`: the canonical non-unital kernel of every listed algebra has type `D`.
* `proposition9_isomorphic_iff`: the listed algebras are pairwise non-isomorphic except the
  listed isomorphisms (relation `PropD.Rel`); proved, no cited result.
-/

noncomputable section

namespace UnitalAlgebras3

open Module Thm5Alg

/-! ## The kernel `D` -/

theorem kernelModel_E_apply (x y : Fin 2 → ℂ) :
    kernelModel .E x y = (x 1 * y 1) • E2 0 + (x 0 * y 0) • E2 1 := by
  have hx : x = x 0 • E2 0 + x 1 • E2 1 := by ext i; fin_cases i <;> simp
  have hy : y = y 0 • E2 0 + y 1 • E2 1 := by ext i; fin_cases i <;> simp
  conv_lhs => rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, kernelModel,
    ofTable2_basis]
  ext i; fin_cases i <;> simp [kernelTable, mul_comm]

/-- `D` is not isomorphic to `N`, `A`, `E` (`D` has `e₃² = 0`, `E` has no `x ≠ 0` with `x² = 0`). -/
theorem eq_D_of_isomorphic {t : KernelType} (h : Isomorphic (kernelModel .D) (kernelModel t)) :
    t = .D := by
  cases t
  · exact absurd (eq_N_of_isomorphic (Isomorphic.symm h)) (by decide)
  · exact absurd (eq_A_of_isomorphic (Isomorphic.symm h)) (by decide)
  · rfl
  · exfalso
    obtain ⟨ψ, hψ⟩ := h
    have h0 : kernelModel .D (E2 1) (E2 1) = 0 := by
      rw [kernelModel, ofTable2_basis]; rfl
    have h1 := hψ (E2 1) (E2 1)
    rw [h0, map_zero, kernelModel_E_apply] at h1
    have a := congrFun h1 0
    have b := congrFun h1 1
    simp at a b
    have hx : ψ (E2 1) = 0 := by
      ext i; fin_cases i <;> simp <;> grind
    exact E2.ne_zero 1 (ψ.injective (hx.trans (map_zero ψ).symm))

/-! ## The list of Proposition 9 -/

/-- The algebras of Proposition 9. -/
inductive PropD
  | a08_1 (α β γ : ℂ)
  | a08_01 (α γ : ℂ)
  | a08_00 (α γ : ℂ)
  | a09 (α ξ₀ ξ₁ ξ₂ : ℂ)
  | a10 (α β ξ₀ ξ₁ ξ₂ : ℂ)

namespace PropD

/-- The commutative algebra `𝒜 = 𝔄⁺`. -/
def alg : PropD → Thm5Alg
  | a08_1 α _ _ => .a08 α
  | a08_01 α _ => .a08 α
  | a08_00 α _ => .a08 α
  | a09 α _ _ _ => .a09 α
  | a10 α β _ _ _ => .a10 α β

/-- The vector `ξ = (ξ₀, ξ₁, ξ₂)`. -/
def xi : PropD → Fin 3 → ℂ
  | a08_1 _ β γ => ![1, β, γ]
  | a08_01 _ γ => ![0, 1, γ]
  | a08_00 _ γ => ![0, 0, γ]
  | a09 _ ξ₀ ξ₁ ξ₂ => ![ξ₀, ξ₁, ξ₂]
  | a10 _ _ ξ₀ ξ₁ ξ₂ => ![ξ₀, ξ₁, ξ₂]

/-- The algebra `𝒜[ξ]`. -/
def mult (Y : PropD) : Mult (Fin 3 → ℂ) := withXi E Y.alg.mult Y.xi

/-- The isomorphisms listed in Proposition 9 (and the identity):
`𝒜₁₀^{α,β}[(ξ₀,ξ₁,ξ₂)] ≅ 𝒜₁₀^{α,-β}[(-ξ₀,-ξ₁,ξ₂)]`. -/
def Rel : PropD → PropD → Prop
  | a08_1 α β γ, a08_1 α' β' γ' => α' = α ∧ β' = β ∧ γ' = γ
  | a08_01 α γ, a08_01 α' γ' => α' = α ∧ γ' = γ
  | a08_00 α γ, a08_00 α' γ' => α' = α ∧ γ' = γ
  | a09 α ξ₀ ξ₁ ξ₂, a09 α' ξ₀' ξ₁' ξ₂' => α' = α ∧ ξ₀' = ξ₀ ∧ ξ₁' = ξ₁ ∧ ξ₂' = ξ₂
  | a10 α β ξ₀ ξ₁ ξ₂, a10 α' β' ξ₀' ξ₁' ξ₂' => α' = α ∧
      ((β' = β ∧ ξ₀' = ξ₀ ∧ ξ₁' = ξ₁ ∧ ξ₂' = ξ₂) ∨
        (β' = -β ∧ ξ₀' = -ξ₀ ∧ ξ₁' = -ξ₁ ∧ ξ₂' = ξ₂))
  | _, _ => False

theorem alg_cases (Y : PropD) :
    (∃ α, Y.alg = .a08 α) ∨ (∃ α, Y.alg = .a09 α) ∨ ∃ α β, Y.alg = .a10 α β := by
  cases Y <;> simp [alg]

end PropD

open PropD

/-! ## Isomorphisms given by Lemma 6 (H) -/

theorem withXi_iso_of_eq {A : Mult (Fin 3 → ℂ)} {ξ ξ' : Fin 3 → ℂ} (h : ξ = ξ') :
    Isomorphic (withXi E A ξ) (withXi E A ξ') := h ▸ Isomorphic.refl _

theorem iso_A08 {ξ ξ' : Fin 3 → ℂ} (α s : ℂ) (hs : s ≠ 0) (e0 : s * ξ' 0 = ξ 0)
    (e1 : s * ξ' 1 = ξ 1) (e2 : s * ξ' 2 = ξ 2 * s) :
    Isomorphic (withXi E (A08 α) ξ) (withXi E (A08 α) ξ') :=
  iso_mk (E 1) (s • E 2)
    ((lemma6_H_A08 α α).2 ⟨mkMap_E0 _ _, s, rfl, hs, mkMap_E1 _ _, mkMap_E2 _ _, by
      rw [detBar_eq, detBarCoord_E, mkMap_E1, mkMap_E2]; simp⟩)
    (by rw [vec3_ext]; simp; grind)

theorem iso_A10 {ξ ξ' : Fin 3 → ℂ} (α β β' s : ℂ) (hs : s = 1 ∨ s = -1) (hβ : β' = s * β)
    (e0 : s * ξ' 0 = ξ 0) (e1 : s * ξ' 1 = ξ 1) (e2 : s * ξ' 2 = ξ 2 * s) :
    Isomorphic (withXi E (A10 α β) ξ) (withXi E (A10 α β') ξ') :=
  iso_mk (E 1) (s • E 2)
    ((lemma6_H_A10 α β α β').2 ⟨mkMap_E0 _ _, s, rfl, hs, hβ, mkMap_E1 _ _, mkMap_E2 _ _, by
      rw [detBar_eq, detBarCoord_E, mkMap_E1, mkMap_E2]; simp⟩)
    (by rw [vec3_ext]; simp; grind)

/-! ## Lemma 6 (H) in coordinates -/

theorem coords_A08 {α α' : ℂ} {ξ ξ' : Fin 3 → ℂ}
    (h : Isomorphic (withXi E (A08 α) ξ) (withXi E (A08 α') ξ')) :
    ∃ s : ℂ, α' = α ∧ s ≠ 0 ∧ s * ξ' 0 = ξ 0 ∧ s * ξ' 1 = ξ 1 ∧ s * ξ' 2 = ξ 2 * s := by
  obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
  obtain ⟨-, s, hα, hs, hu, hv, -⟩ := (lemma6_H_A08 α α').1 hiso
  rw [hu, hv, vec3_ext] at heq
  simp at heq
  exact ⟨s, hα, hs, by grind, by grind, by grind⟩

theorem coords_A09 {α α' : ℂ} {ξ ξ' : Fin 3 → ℂ}
    (h : Isomorphic (withXi E (A09 α) ξ) (withXi E (A09 α') ξ')) :
    α' = α ∧ ξ' 0 = ξ 0 ∧ ξ' 1 = ξ 1 ∧ ξ' 2 = ξ 2 := by
  obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
  obtain ⟨hα, rfl⟩ := (lemma6_H_A09 α α').1 hiso
  rw [vec3_ext] at heq
  simp at heq
  exact ⟨hα, by grind, by grind, by grind⟩

theorem coords_A10 {α β α' β' : ℂ} {ξ ξ' : Fin 3 → ℂ}
    (h : Isomorphic (withXi E (A10 α β) ξ) (withXi E (A10 α' β') ξ')) :
    ∃ s : ℂ, α' = α ∧ (s = 1 ∨ s = -1) ∧ β' = s * β ∧ s * ξ' 0 = ξ 0 ∧ s * ξ' 1 = ξ 1 ∧
      s * ξ' 2 = ξ 2 * s := by
  obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
  obtain ⟨-, s, hα, hs, hβ, hu, hv, -⟩ := (lemma6_H_A10 α β α' β').1 hiso
  rw [hu, hv, vec3_ext] at heq
  simp at heq
  exact ⟨s, hα, hs, hβ, by grind, by grind, by grind⟩

/-! ## Normal forms -/

theorem normal_A08 (α : ℂ) (ξ : Fin 3 → ℂ) :
    ∃ Y : PropD, Isomorphic (withXi E (A08 α) ξ) Y.mult := by
  by_cases h0 : ξ 0 = 0
  · by_cases h1 : ξ 1 = 0
    · exact ⟨a08_00 α (ξ 2), iso_A08 α 1 one_ne_zero (by simp [xi, h0]) (by simp [xi, h1])
        (by simp [xi])⟩
    · exact ⟨a08_01 α (ξ 2), iso_A08 α (ξ 1) h1 (by simp [xi, h0]) (by simp [xi])
        (by simp [xi]; ring)⟩
  · exact ⟨a08_1 α (ξ 1 / ξ 0) (ξ 2), iso_A08 α (ξ 0) h0 (by simp [xi])
      (by simp [xi]; field_simp) (by simp [xi]; ring)⟩

theorem normal_A09 (α : ℂ) (ξ : Fin 3 → ℂ) :
    ∃ Y : PropD, Isomorphic (withXi E (A09 α) ξ) Y.mult :=
  ⟨a09 α (ξ 0) (ξ 1) (ξ 2), withXi_iso_of_eq (by rw [vec3_ext]; simp [xi])⟩

theorem normal_A10 (α β : ℂ) (ξ : Fin 3 → ℂ) :
    ∃ Y : PropD, Isomorphic (withXi E (A10 α β) ξ) Y.mult :=
  ⟨a10 α β (ξ 0) (ξ 1) (ξ 2), withXi_iso_of_eq (by rw [vec3_ext]; simp [xi])⟩

/-! ## Proposition 9 -/

/-- **Proposition 9**, existence. Let `𝔄` be a complex 3-dimensional unital algebra with the
canonical non-unital kernel of type `D`. Then `𝔄` is isomorphic to one of the algebras
`𝒜₀₈^α[ξ]`, `ξ ∈ {(1,β,γ), (0,1,γ), (0,0,γ)}`; `𝒜₀₉^α[ξ]`, `ξ` arbitrary;
`𝒜₁₀^{α,β}[ξ]`, `ξ` arbitrary. (Uses the cited existence part of Theorem 5.) -/
theorem proposition9_existence (thm5 : Theorem5Existence.{u}) {V : Type u} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3)
    (he : IsUnitOf m e) (hD : HasType m e (tau_symm_unit hdim he) .D) :
    ∃ Y : PropD, Isomorphic m Y.mult := by
  obtain ⟨A, ξ, hA5, hsA, hmA⟩ := corollary4_i thm5 V m hdim ⟨e, he⟩
  obtain ⟨X, rfl⟩ := (inTheorem5List_iff A).1 hA5
  obtain ⟨ψ, hψ⟩ := hsA
  have hψe : ψ e = E 0 :=
    IsIso.map_unit (g := (ψ : V →ₗ[ℂ] (Fin 3 → ℂ))) ⟨ψ.bijective, hψ⟩ (symm_isUnitOf he)
      X.isUnitOf
  have h6X : tau X.mult (E 0) = 6 := tau_unit (Module.finrank_fin_fun ℂ) X.isUnitOf
  have hmu := mu_isomorphic (tau_symm_unit hdim he) h6X ψ hψ hψe
  have hDX : X.kernelType = .D :=
    eq_D_of_isomorphic ((Isomorphic.symm hD).trans (hmu.trans (theorem5_kernel' X h6X).symm))
  cases X <;> simp [Thm5Alg.kernelType] at hDX
  · obtain ⟨Y, hY⟩ := normal_A08 _ ξ; exact ⟨Y, hmA.trans hY⟩
  · obtain ⟨Y, hY⟩ := normal_A09 _ ξ; exact ⟨Y, hmA.trans hY⟩
  · obtain ⟨Y, hY⟩ := normal_A10 _ _ ξ; exact ⟨Y, hmA.trans hY⟩

/-- The canonical non-unital kernel of every algebra of the list has type `D`. -/
theorem proposition9_type (Y : PropD) :
    HasType Y.mult (E 0) (tau_symm_unit (Module.finrank_fin_fun ℂ)
      (withXi_isUnitOf Y.alg.isCommutative Y.alg.isUnitOf Y.xi)) .D := by
  have hk : Y.alg.kernelType = .D := by cases Y <;> rfl
  have key : ∀ (m : Mult (Fin 3 → ℂ)) (_ : m = Y.alg.mult) (h6 : tau m (E 0) = 6),
      Isomorphic (mu m (E 0) h6) (kernelModel .D) := by
    rintro m rfl h6
    rw [← hk]
    exact (theorem5_kernel' Y.alg h6).symm
  exact key _ (symm_withXi Y.alg.isCommutative Y.xi) _

theorem PropD.rel_A08 (Y Y' : PropD) (α α' : ℂ) (hY : Y.alg = .a08 α) (hY' : Y'.alg = .a08 α')
    (h : ∃ s : ℂ, α' = α ∧ s ≠ 0 ∧ s * Y'.xi 0 = Y.xi 0 ∧ s * Y'.xi 1 = Y.xi 1 ∧
      s * Y'.xi 2 = Y.xi 2 * s) : Y.Rel Y' := by
  obtain ⟨s, hα, hs, e0, e1, e2⟩ := h
  cases Y <;> simp [PropD.alg] at hY <;> cases Y' <;> simp [PropD.alg] at hY' <;>
    simp [PropD.xi] at e0 e1 e2 <;> simp only [PropD.Rel] <;> grind

theorem PropD.rel_A09 (Y Y' : PropD) (α α' : ℂ) (hY : Y.alg = .a09 α) (hY' : Y'.alg = .a09 α')
    (h : α' = α ∧ Y'.xi 0 = Y.xi 0 ∧ Y'.xi 1 = Y.xi 1 ∧ Y'.xi 2 = Y.xi 2) : Y.Rel Y' := by
  obtain ⟨hα, e0, e1, e2⟩ := h
  cases Y <;> simp [PropD.alg] at hY <;> cases Y' <;> simp [PropD.alg] at hY' <;>
    simp [PropD.xi] at e0 e1 e2 <;> simp only [PropD.Rel] <;> grind

theorem PropD.rel_A10 (Y Y' : PropD) (α β α' β' : ℂ) (hY : Y.alg = .a10 α β)
    (hY' : Y'.alg = .a10 α' β')
    (h : ∃ s : ℂ, α' = α ∧ (s = 1 ∨ s = -1) ∧ β' = s * β ∧ s * Y'.xi 0 = Y.xi 0 ∧
      s * Y'.xi 1 = Y.xi 1 ∧ s * Y'.xi 2 = Y.xi 2 * s) : Y.Rel Y' := by
  obtain ⟨s, hα, hs, hβ, e0, e1, e2⟩ := h
  cases Y <;> simp [PropD.alg] at hY <;> cases Y' <;> simp [PropD.alg] at hY' <;>
    simp [PropD.xi] at e0 e1 e2 <;> simp only [PropD.Rel] <;> grind

/-- **Proposition 9**, second statement: all listed algebras are non-isomorphic, except
`𝒜₁₀^{α,β}[(ξ₀,ξ₁,ξ₂)] ≅ 𝒜₁₀^{α,-β}[(-ξ₀,-ξ₁,ξ₂)]`. -/
theorem PropD.rel_of_isomorphic {Y Y' : PropD} (h : Isomorphic Y.mult Y'.mult) : Y.Rel Y' := by
  have hb : Y.alg.Rel Y'.alg := by
    have := Isomorphic.symm_mult h
    rw [PropD.mult, PropD.mult, symm_withXi Y.alg.isCommutative,
      symm_withXi Y'.alg.isCommutative] at this
    exact (theorem5_isomorphic_iff _ _).1 this
  rw [PropD.mult, PropD.mult] at h
  rcases Y.alg_cases with ⟨α, h1⟩ | ⟨α, h1⟩ | ⟨α, β, h1⟩ <;>
    rcases Y'.alg_cases with ⟨α', h2⟩ | ⟨α', h2⟩ | ⟨α', β', h2⟩ <;>
    rw [h1, h2] at hb <;> (try exact (hb : False).elim) <;> rw [h1, h2] at h
  · exact PropD.rel_A08 Y Y' α α' h1 h2 (coords_A08 h)
  · exact PropD.rel_A09 Y Y' α α' h1 h2 (coords_A09 h)
  · exact PropD.rel_A10 Y Y' α β α' β' h1 h2 (coords_A10 h)

/-- The isomorphisms listed in Proposition 9 exist. -/
theorem PropD.isomorphic_of_rel {Y Y' : PropD} (hR : Y.Rel Y') : Isomorphic Y.mult Y'.mult := by
  rcases Y with ⟨α, β, γ⟩ | ⟨α, γ⟩ | ⟨α, γ⟩ | ⟨α, a, b, c⟩ | ⟨α, β, a, b, c⟩ <;>
    rcases Y' with ⟨α', β', γ'⟩ | ⟨α', γ'⟩ | ⟨α', γ'⟩ | ⟨α', a', b', c'⟩ | ⟨α', β', a', b', c'⟩ <;>
    (try exact (hR : False).elim) <;> simp only [PropD.Rel] at hR <;>
    simp only [PropD.mult, PropD.alg, PropD.xi, Thm5Alg.mult]
  · obtain ⟨rfl, rfl, rfl⟩ := hR
    exact Isomorphic.refl _
  · obtain ⟨rfl, rfl⟩ := hR
    exact Isomorphic.refl _
  · obtain ⟨rfl, rfl⟩ := hR
    exact Isomorphic.refl _
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hR
    exact Isomorphic.refl _
  · obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := hR
    · exact Isomorphic.refl _
    · exact iso_A10 _ _ _ (-1) (Or.inr rfl) (by ring) (by simp) (by simp) (by simp)

/-- **Proposition 9**, second statement, as an equivalence. -/
theorem proposition9_isomorphic_iff (Y Y' : PropD) : Isomorphic Y.mult Y'.mult ↔ Y.Rel Y' :=
  ⟨PropD.rel_of_isomorphic, PropD.isomorphic_of_rel⟩

end UnitalAlgebras3
