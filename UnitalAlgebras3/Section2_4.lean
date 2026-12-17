import UnitalAlgebras3.Section2_3

/-!
# Section 2.4 of *Classification of 3-dimensional unital algebras*: the case `E`

Formalization of **Proposition 10** of the paper by M. Eraliyeva and I. Kaygorodov.

* `proposition10_existence`: a 3-dimensional unital algebra whose canonical non-unital kernel
  has type `E` is isomorphic to an algebra `𝒜₁₁^{α,β,γ}[ξ]` (uses the cited existence part of
  Theorem 5, the hypothesis `Theorem5Existence`).
* `proposition10_type`: the canonical non-unital kernel of every `𝒜₁₁^{α,β,γ}[ξ]` has type `E`.
* `proposition10_isomorphic_iff`: the isomorphism criterion; proved, no cited result.
-/

noncomputable section

namespace UnitalAlgebras3

open Module Thm5Alg

/-- `E` is not isomorphic to `N`, `A`, `D`. -/
theorem eq_E_of_isomorphic {t : KernelType} (h : Isomorphic (kernelModel .E) (kernelModel t)) :
    t = .E := by
  cases t
  · exact absurd (eq_N_of_isomorphic (Isomorphic.symm h)) (by decide)
  · exact absurd (eq_A_of_isomorphic (Isomorphic.symm h)) (by decide)
  · exact absurd (eq_D_of_isomorphic (Isomorphic.symm h)) (by decide)
  · rfl

/-! ## Isomorphisms given by Lemma 6 (I) -/

/-- `g(e₂) = ε²e₂`, `g(e₃) = εe₃`: `ξ' = (ξ₀, ε²ξ₁, εξ₂)`. -/
theorem iso_A11_1 (α β γ ε : ℂ) (hε : ε ^ 3 = 1) {ξ ξ' : Fin 3 → ℂ} (e0 : ξ' 0 = ξ 0)
    (e1 : ξ' 1 = ε ^ 2 * ξ 1) (e2 : ξ' 2 = ε * ξ 2) :
    Isomorphic (withXi E (A11 α β γ) ξ) (withXi E (A11 (ε ^ 2 * α) β (ε * γ)) ξ') :=
  iso_mk (ε ^ 2 • E 1) (ε • E 2)
    ((lemma6_I α β γ (ε ^ 2 * α) β (ε * γ)).2 ⟨mkMap_E0 _ _, ε, hε,
      Or.inl ⟨mkMap_E1 _ _, mkMap_E2 _ _, ⟨rfl, rfl, rfl⟩, by
        rw [detBar_eq, detBarCoord_E, mkMap_E1, mkMap_E2]; simp; grind⟩⟩)
    (by rw [vec3_ext]; simp; grind)

/-- `g(e₂) = ε²e₃`, `g(e₃) = εe₂`: `ξ' = (-ξ₀, -εξ₂, -ε²ξ₁)`. -/
theorem iso_A11_2 (α β γ ε : ℂ) (hε : ε ^ 3 = 1) {ξ ξ' : Fin 3 → ℂ} (e0 : ξ' 0 = -ξ 0)
    (e1 : ξ' 1 = -(ε * ξ 2)) (e2 : ξ' 2 = -(ε ^ 2 * ξ 1)) :
    Isomorphic (withXi E (A11 α β γ) ξ) (withXi E (A11 (ε * γ) β (ε ^ 2 * α)) ξ') :=
  iso_mk (ε ^ 2 • E 2) (ε • E 1)
    ((lemma6_I α β γ (ε * γ) β (ε ^ 2 * α)).2 ⟨mkMap_E0 _ _, ε, hε,
      Or.inr ⟨mkMap_E1 _ _, mkMap_E2 _ _, ⟨rfl, rfl, rfl⟩, by
        rw [detBar_eq, detBarCoord_E, mkMap_E1, mkMap_E2]; simp; grind⟩⟩)
    (by rw [vec3_ext]; simp; grind)

/-! ## Proposition 10 -/

/-- **Proposition 10**, existence. Let `𝔄` be a complex 3-dimensional unital algebra with the
canonical non-unital kernel of type `E`. Then `𝔄` is isomorphic to an algebra
`𝒜₁₁^{α,β,γ}[ξ]`, `ξ ∈ 𝒜₁₁^{α,β,γ}`. (Uses the cited existence part of Theorem 5.) -/
theorem proposition10_existence (thm5 : Theorem5Existence.{u}) {V : Type u} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3)
    (he : IsUnitOf m e) (hE : HasType m e (tau_symm_unit hdim he) .E) :
    ∃ α β γ : ℂ, ∃ ξ : Fin 3 → ℂ, Isomorphic m (withXi E (A11 α β γ) ξ) := by
  obtain ⟨A, ξ, hA5, hsA, hmA⟩ := corollary4_i thm5 V m hdim ⟨e, he⟩
  obtain ⟨X, rfl⟩ := (inTheorem5List_iff A).1 hA5
  obtain ⟨ψ, hψ⟩ := hsA
  have hψe : ψ e = E 0 :=
    IsIso.map_unit (g := (ψ : V →ₗ[ℂ] (Fin 3 → ℂ))) ⟨ψ.bijective, hψ⟩ (symm_isUnitOf he)
      X.isUnitOf
  have h6X : tau X.mult (E 0) = 6 := tau_unit (Module.finrank_fin_fun ℂ) X.isUnitOf
  have hmu := mu_isomorphic (tau_symm_unit hdim he) h6X ψ hψ hψe
  have hEX : X.kernelType = .E :=
    eq_E_of_isomorphic ((Isomorphic.symm hE).trans (hmu.trans (theorem5_kernel' X h6X).symm))
  cases X <;> simp [Thm5Alg.kernelType] at hEX
  exact ⟨_, _, _, ξ, hmA⟩

/-- The canonical non-unital kernel of every `𝒜₁₁^{α,β,γ}[ξ]` has type `E`. -/
theorem proposition10_type (α β γ : ℂ) (ξ : Fin 3 → ℂ) :
    HasType (withXi E (A11 α β γ) ξ) (E 0) (tau_symm_unit (Module.finrank_fin_fun ℂ)
      (withXi_isUnitOf (Thm5Alg.a11 α β γ).isCommutative (Thm5Alg.a11 α β γ).isUnitOf ξ)) .E := by
  have key : ∀ (m : Mult (Fin 3 → ℂ)) (_ : m = (Thm5Alg.a11 α β γ).mult)
      (h6 : tau m (E 0) = 6), Isomorphic (mu m (E 0) h6) (kernelModel .E) := by
    rintro m rfl h6
    exact (theorem5_kernel' (.a11 α β γ) h6).symm
  exact key _ (symm_withXi (Thm5Alg.a11 α β γ).isCommutative ξ) _

/-- **Proposition 10**, second statement:
`𝒜₁₁^{α,β,γ}[(ξ₀,ξ₁,ξ₂)] ≅ 𝒜₁₁^{α',β',γ'}[(ξ₀',ξ₁',ξ₂')]` if and only if `β' = β` and, for some
`ε` with `ε³ = 1`, `(α',γ',ξ₀',ξ₁',ξ₂') = (ε²α, εγ, ξ₀, ε²ξ₁, εξ₂)` or
`(α',γ',ξ₀',ξ₁',ξ₂') = (εγ, ε²α, -ξ₀, -εξ₂, -ε²ξ₁)`. -/
theorem proposition10_isomorphic_iff (α β γ ξ₀ ξ₁ ξ₂ α' β' γ' ξ₀' ξ₁' ξ₂' : ℂ) :
    Isomorphic (withXi E (A11 α β γ) ![ξ₀, ξ₁, ξ₂])
        (withXi E (A11 α' β' γ') ![ξ₀', ξ₁', ξ₂']) ↔
      β' = β ∧ ∃ ε : ℂ, ε ^ 3 = 1 ∧
        ((α' = ε ^ 2 * α ∧ γ' = ε * γ ∧ ξ₀' = ξ₀ ∧ ξ₁' = ε ^ 2 * ξ₁ ∧ ξ₂' = ε * ξ₂) ∨
          (α' = ε * γ ∧ γ' = ε ^ 2 * α ∧ ξ₀' = -ξ₀ ∧ ξ₁' = -(ε * ξ₂) ∧
            ξ₂' = -(ε ^ 2 * ξ₁))) := by
  constructor
  · intro h
    obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
    obtain ⟨-, ε, hε, ⟨hu, hv, ⟨hα, hβ, hγ⟩, -⟩ | ⟨hu, hv, ⟨hα, hβ, hγ⟩, -⟩⟩ :=
      (lemma6_I α β γ α' β' γ').1 hiso
    · rw [hu, hv, vec3_ext] at heq
      simp at heq
      exact ⟨hβ, ε, hε, Or.inl ⟨hα, hγ, by grind, by grind, by grind⟩⟩
    · rw [hu, hv, vec3_ext] at heq
      simp at heq
      exact ⟨hβ, ε, hε, Or.inr ⟨hα, hγ, by grind, by grind, by grind⟩⟩
  · rintro ⟨rfl, ε, hε, ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact iso_A11_1 _ _ _ ε hε (by simp) (by simp) (by simp)
    · exact iso_A11_2 _ _ _ ε hε (by simp) (by simp) (by simp)

end UnitalAlgebras3
