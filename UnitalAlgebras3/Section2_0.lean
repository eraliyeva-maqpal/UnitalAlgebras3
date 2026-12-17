import UnitalAlgebras3.Section1_3Phi

/-!
# Section 2, introduction: the invariant conditions `ξ₀ = 0` and `ξ₁ = ξ₂ = 0`

"If `g(e₁) = e₁`, then `g(ξ) = ξ₀e₁ + ξ₁g(e₂) + ξ₂g(e₃)`" is `map_eq_of_unit` (Section 1.3).

"Note that every isomorphism maps `e₁` to `e₁` and the canonical complement `V` onto `V`; hence for
`𝒜₀₁`–`𝒜₀₇^α` and `𝒜₁₁^{α,β,γ}` the conditions `ξ₀ = 0` and `ξ₁ = ξ₂ = 0` are invariant."

* `section2_map_unit_canonComp`: the first half, for all algebras of Theorem 5;
* `section2_invariant`: invariance under `ξ ↦ det(ḡ)⁻¹ g(ξ)` for every isomorphism
  `g : 𝒜 → 𝒜'` of algebras of Theorem 5 (also between different members of a family);
* `section2_invariant_star`: invariance under the action `⋆` of `Aut(𝒜)`;
* `section2_invariant_isomorphic`: the conditions are invariants of the algebra `𝒜[ξ]`.
-/

noncomputable section

namespace UnitalAlgebras3

open Module

/-- Every isomorphism between algebras of Theorem 5 maps `e₁` to `e₁` and `V` onto `V`. -/
theorem section2_map_unit_canonComp (X Y : Thm5Alg) {g : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)}
    (hg : IsIso X.mult Y.mult g) :
    g (E 0) = E 0 ∧ (canonComp X.mult).map g = canonComp Y.mult :=
  ⟨hg.map_unit X.isUnitOf Y.isUnitOf, hg.map_canonComp⟩

/-- For `𝒜₀₁`–`𝒜₀₇^α` and `𝒜₁₁^{α,β,γ}`, where `V = ⟨e₂, e₃⟩`, one has `τ(ξ) = 6ξ₀`. -/
theorem Thm5Alg.tau_eq (X : Thm5Alg) (hX : X.family ≤ 7 ∨ X.family = 11) (ξ : Fin 3 → ℂ) :
    tau X.mult ξ = 6 * ξ 0 := by
  have hV := canonComp_eq_span_e2_e3 X hX
  have h1 : tau X.mult (E 1) = 0 := by
    have : E 1 ∈ canonComp X.mult := hV ▸ Submodule.subset_span (by simp)
    exact this
  have h2 : tau X.mult (E 2) = 0 := by
    have : E 2 ∈ canonComp X.mult := hV ▸ Submodule.subset_span (by simp)
    exact this
  conv_lhs => rw [repr_three E ξ]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, X.tau_E0]
  simp [mul_comm]

/-- The conditions `ξ₀ = 0` and `ξ₁ = ξ₂ = 0` are invariant for `𝒜₀₁`–`𝒜₀₇^α` and
`𝒜₁₁^{α,β,γ}`: if `g : 𝒜 → 𝒜'` is an isomorphism (`𝒜'` an algebra of Theorem 5) and
`ξ' = det(ḡ)⁻¹ g(ξ)`, then `ξ₀' = 0 ⇔ ξ₀ = 0` and `ξ₁' = ξ₂' = 0 ⇔ ξ₁ = ξ₂ = 0`. -/
theorem section2_invariant (X Y : Thm5Alg) (hX : X.family ≤ 7 ∨ X.family = 11)
    {g : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)} (hg : IsIso X.mult Y.mult g) (hg0 : g (E 0) = E 0)
    (ξ ξ' : Fin 3 → ℂ) (hξ : ξ' = (detBar E g hg0)⁻¹ • g ξ) :
    (ξ' 0 = 0 ↔ ξ 0 = 0) ∧ ((ξ' 1 = 0 ∧ ξ' 2 = 0) ↔ (ξ 1 = 0 ∧ ξ 2 = 0)) := by
  have hne : (detBar E g hg0)⁻¹ ≠ 0 := by
    rw [detBar_eq]; exact inv_ne_zero (detBarCoord_ne_zero hg.1.1 hg0)
  have hY : Y.family ≤ 7 ∨ Y.family = 11 := by
    have hf : X.family = Y.family := by
      by_contra h
      exact lemma6_cross X Y h hg
    rwa [← hf]
  have h0 : g ξ 0 = ξ 0 := by
    have ht : tau Y.mult (g ξ) = tau X.mult ξ :=
      tau_iso (LinearEquiv.ofBijective g hg.1) (fun x y => hg.2 x y) ξ
    rw [Y.tau_eq hY, X.tau_eq hX] at ht
    exact mul_left_cancel₀ (by norm_num) ht
  -- `ξ₁ = ξ₂ = 0` means `ξ = ξ₀ e₁`
  have hline : ∀ v : Fin 3 → ℂ, (v 1 = 0 ∧ v 2 = 0) ↔ v = v 0 • E 0 := by
    intro v
    rw [vec3_ext]
    simp
  subst hξ
  refine ⟨?_, ?_⟩
  · simp [hne, h0]
  · have h1 : (g ξ 1 = 0 ∧ g ξ 2 = 0) ↔ (ξ 1 = 0 ∧ ξ 2 = 0) := by
      rw [hline (g ξ), hline ξ, h0]
      constructor
      · intro h
        apply hg.1.1
        rw [map_smul, hg0]
        exact h
      · intro h
        conv_lhs => rw [h]
        rw [map_smul, hg0]
    simpa [hne] using h1

/-- The conditions `ξ₀ = 0` and `ξ₁ = ξ₂ = 0` are invariant under the action
`g ⋆ ξ = det(ḡ)⁻¹ g(ξ)` of `Aut(𝒜)`, for `𝒜₀₁`–`𝒜₀₇^α` and `𝒜₁₁^{α,β,γ}`. -/
theorem section2_invariant_star (X : Thm5Alg) (hX : X.family ≤ 7 ∨ X.family = 11)
    (g : Aut X.mult) (ξ : Fin 3 → ℂ) :
    (star (b := E) X.isUnitOf g ξ 0 = 0 ↔ ξ 0 = 0) ∧
      ((star (b := E) X.isUnitOf g ξ 1 = 0 ∧ star (b := E) X.isUnitOf g ξ 2 = 0) ↔
        (ξ 1 = 0 ∧ ξ 2 = 0)) :=
  section2_invariant X X hX
    (g := ((g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)))
    ⟨(g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)).bijective, g.2⟩ (Aut.map_unit (b := E) X.isUnitOf g)
    ξ _ rfl

/-- Consequently, the conditions depend only on the isomorphism class of `𝒜[ξ]`. -/
theorem section2_invariant_isomorphic (X Y : Thm5Alg) (hX : X.family ≤ 7 ∨ X.family = 11)
    (ξ ξ' : Fin 3 → ℂ) (h : Isomorphic (withXi E X.mult ξ) (withXi E Y.mult ξ')) :
    (ξ' 0 = 0 ↔ ξ 0 = 0) ∧ ((ξ' 1 = 0 ∧ ξ' 2 = 0) ↔ (ξ 1 = 0 ∧ ξ 2 = 0)) := by
  obtain ⟨g, hmul, hg0, hξ⟩ := (isomorphic_withXi_iff X.isCommutative X.isUnitOf
    Y.isCommutative Y.isUnitOf ξ ξ').1 h
  exact section2_invariant X Y hX ⟨g.bijective, hmul⟩ hg0 ξ ξ' hξ

end UnitalAlgebras3
