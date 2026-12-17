import UnitalAlgebras3.Section1_3

/-!
# Section 1.3 (unnumbered statement before Lemma 6): isomorphisms and the forms `φ`

"By [EK, Lemma 1], every isomorphism between two algebras of Theorem 5 maps `V` onto `V` and
induces an isomorphism of the canonical non-unital kernels preserving the forms `φ`."

The statement is proved here (it is not used as a hypothesis), first for arbitrary unital algebras
with `τ(e₁) = 6` (`IsIso.map_canonComp`, `IsIso.kernel_phi`), then for the algebras of Theorem 5
(`theorem5_iso_kernel_phi`).
-/

noncomputable section

namespace UnitalAlgebras3

open Module

section General

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An isomorphism maps the canonical complement `V` onto the canonical complement `V`. -/
theorem IsIso.map_canonComp {m : Mult V} {m' : Mult W} {g : V →ₗ[ℂ] W} (hg : IsIso m m' g) :
    (canonComp m).map g = canonComp m' := by
  have ht : ∀ x, tau m' (g x) = tau m x := fun x =>
    tau_iso (LinearEquiv.ofBijective g hg.1) (fun x y => hg.2 x y) x
  ext w
  simp only [Submodule.mem_map, canonComp, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [ht, hx]
  · intro hw
    obtain ⟨x, rfl⟩ := hg.1.2 w
    exact ⟨x, by rw [← ht, hw], rfl⟩

/-- An isomorphism `g` of unital algebras maps `V` onto `V`, and its restriction `h : V → V` is an
isomorphism of the canonical non-unital kernels `(V, μ)` which preserves the forms `φ`. -/
theorem IsIso.kernel_phi {m : Mult V} {m' : Mult W} {e : V} {e' : W} {g : V →ₗ[ℂ] W}
    (hg : IsIso m m' g) (he : IsUnitOf m e) (he' : IsUnitOf m' e') (h6 : tau m e = 6)
    (h6' : tau m' e' = 6) :
    (canonComp m).map g = canonComp m' ∧
      ∃ h : canonComp m →ₗ[ℂ] canonComp m', (∀ x, (h x : W) = g x) ∧
        IsIso (mu m e h6) (mu m' e' h6') h ∧
        ∀ x y, phi m' (h x) (h y) = phi m x y := by
  have hge : g e = e' := hg.map_unit he he'
  have ht : ∀ x, tau m' (g x) = tau m x := fun x =>
    tau_iso (LinearEquiv.ofBijective g hg.1) (fun x y => hg.2 x y) x
  have hmap := hg.map_canonComp
  have hmem : ∀ x ∈ canonComp m, g x ∈ canonComp m' := fun x hx =>
    hmap ▸ Submodule.mem_map_of_mem hx
  refine ⟨hmap, g.restrict hmem, fun x => rfl, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y hxy
    exact Subtype.ext (hg.1.1 (congrArg Subtype.val hxy))
  · rintro ⟨w, hw⟩
    rw [← hmap] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro x y
    refine Subtype.ext ?_
    change g (mu m e h6 x y : V) = (mu m' e' h6' (g.restrict hmem x) (g.restrict hmem y) : W)
    rw [mu_apply, mu_apply, proj_apply, proj_apply]
    change _ = m' (g x) (g y) - ((1 / 6 : ℂ) * tau m' (m' (g x) (g y))) • e'
    rw [map_sub, map_smul, hge, ← hg.2 x y, ht]
  · intro x y
    rw [phi_apply, phi_apply]
    change (1 / 6 : ℂ) * tau m' (m' (g x) (g y)) = _
    rw [← hg.2 x y, ht]

end General

/-- `τ(e₁) = 6` for the algebras of Theorem 5. -/
theorem Thm5Alg.tau_E0 (X : Thm5Alg) : tau X.mult (E 0) = 6 :=
  tau_unit (Module.finrank_fin_fun ℂ) X.isUnitOf

/-- Every isomorphism `g` between two algebras of Theorem 5 maps `V` onto `V` and induces an
isomorphism `h` of the canonical non-unital kernels preserving the forms `φ`. -/
theorem theorem5_iso_kernel_phi (X Y : Thm5Alg) {g : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)}
    (hg : IsIso X.mult Y.mult g) :
    (canonComp X.mult).map g = canonComp Y.mult ∧
      ∃ h : canonComp X.mult →ₗ[ℂ] canonComp Y.mult, (∀ x, (h x : Fin 3 → ℂ) = g x) ∧
        IsIso (mu X.mult (E 0) X.tau_E0) (mu Y.mult (E 0) Y.tau_E0) h ∧
        ∀ x y, phi Y.mult (h x) (h y) = phi X.mult x y :=
  hg.kernel_phi X.isUnitOf Y.isUnitOf X.tau_E0 Y.tau_E0

end UnitalAlgebras3
