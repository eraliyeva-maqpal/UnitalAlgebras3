import UnitalAlgebras3.Section3_1

/-!
# General facts of Section 3.1, for arbitrary complex algebras

* the fact cited from [Popov] in (e): a flexible algebra is noncommutative Jordan iff `𝔄⁺` is a
  Jordan algebra (`popov_general`), for algebras of any dimension;
* a Jordan algebra is power-associative (`IsJordan.isPowerAssociative`);
* the inclusion "noncommutative Jordan ⊂ power-associative" (`IsNoncommJordan.isPowerAssociative`),
  for algebras of any dimension.

No hypotheses, no cited results.
-/

noncomputable section

set_option maxHeartbeats 4000000

namespace UnitalAlgebras3

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ## Flexible algebras -/

/-- The linearized flexible identity `(a,b,c) + (c,b,a) = 0`. -/
theorem IsFlexible.lin {m : Mult V} (hf : IsFlexible m) (a b c : V) :
    assoc m a b c + assoc m c b a = 0 := by
  have h := hf (a + c) b
  have ha := hf a b
  have hc := hf c b
  simp only [assoc, map_add, LinearMap.add_apply] at h ha hc ⊢
  linear_combination (norm := module) h - ha - hc

theorem symm_self (m : Mult V) (x : V) : symm m x x = m x x := by
  rw [symm_apply]; module

/-- In a flexible algebra the Jordan identity of `𝔄⁺` and the identity `(x²y)x = x²(yx)` of `𝔄`
have the same defect. -/
theorem IsFlexible.jordan_symm_eq {m : Mult V} (hf : IsFlexible m) (x y : V) :
    symm m (symm m (symm m x x) y) x - symm m (symm m x x) (symm m y x) =
      m (m (m x x) y) x - m (m x x) (m y x) := by
  have hb := hf.lin x y (m x x)
  have hc1 := hf.lin y x x
  have hc2 := hf.lin (m y x) x x
  have hd1 := hf.lin y x (m x x)
  have hd2 := hf.lin y (m x x) x
  have h3 : m (m x x) x = m x (m x x) := by
    have := hf x x; rwa [assoc, sub_eq_zero] at this
  have h3a : m y (m x (m x x)) = m y (m (m x x) x) := by rw [h3]
  have h3b : m (m x (m x x)) y = m (m (m x x) x) y := by rw [h3]
  have ha1 : m (m x y) x = m x (m y x) := by
    have := hf x y; rwa [assoc, sub_eq_zero] at this
  have ha2 : m (m x (m x y)) x = m x (m (m x y) x) := by
    have := hf x (m x y); rwa [assoc, sub_eq_zero] at this
  have ha3 : m x (m (m x y) x) = m x (m x (m y x)) := by rw [ha1]
  have hc1' : m (assoc m y x x + assoc m x x y) x = 0 := by
    rw [hc1, map_zero, LinearMap.zero_apply]
  rw [symm_self]
  simp only [assoc, symm_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply] at hb hc1' hc2 hd1 hd2 ⊢
  linear_combination (norm := module) (1 / 4 : ℂ) • (hd1 - hd2 + h3a + h3b) -
    (1 / 2 : ℂ) • (hc1' - hc2 + ha2 + ha3) - (1 / 4 : ℂ) • hb

/-- **The fact cited from [Popov] in (e)**, for arbitrary algebras: a flexible algebra is
noncommutative Jordan iff `𝔄⁺` is a Jordan algebra. -/
theorem popov_general {m : Mult V} (hf : IsFlexible m) : IsNoncommJordan m ↔ IsJordan (symm m) := by
  constructor
  · intro h
    refine ⟨symm_isCommutative m, fun x y => ?_⟩
    have := hf.jordan_symm_eq x y
    rw [h.2 x y, sub_self, sub_eq_zero] at this
    exact this
  · intro h
    refine ⟨hf, fun x y => ?_⟩
    have := hf.jordan_symm_eq x y
    rw [h.2 x y, sub_self] at this
    exact sub_eq_zero.1 this.symm

/-- In a flexible algebra every `[a, ·]` is a derivation of `𝔄⁺`. -/
theorem IsFlexible.bracket_symm {m : Mult V} (hf : IsFlexible m) (a b c : V) :
    bracket m a (symm m b c) = symm m (bracket m a b) c + symm m b (bracket m a c) := by
  have h1 := hf.lin a b c
  have h2 := hf.lin b a c
  have h3 := hf.lin a c b
  simp only [assoc, bracket_apply, symm_apply, map_add, map_sub, map_smul,
    LinearMap.sub_apply] at h1 h2 h3 ⊢
  linear_combination (norm := module) (-(1 / 2) : ℂ) • h1 + (1 / 2 : ℂ) • h2 - (1 / 2 : ℂ) • h3

/-! ## Subalgebras spanned by a set -/

theorem isSubalgebra_span {m : Mult V} {s : Set V}
    (h : ∀ a ∈ s, ∀ b ∈ s, m a b ∈ Submodule.span ℂ s) : IsSubalgebra m (Submodule.span ℂ s) := by
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem a ha' =>
    induction hb using Submodule.span_induction with
    | mem b hb' => exact h a ha' b hb'
    | zero => simp
    | add b c _ _ hb hc => rw [map_add]; exact add_mem hb hc
    | smul r b _ hb => rw [map_smul]; exact Submodule.smul_mem _ r hb
  | zero => simp
  | add a c _ _ ha hc => rw [map_add, LinearMap.add_apply]; exact add_mem ha hc
  | smul r a _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

theorem assoc_add_left (m : Mult V) (a a' b c : V) :
    assoc m (a + a') b c = assoc m a b c + assoc m a' b c := by
  simp only [assoc, map_add, LinearMap.add_apply]; abel

theorem assoc_add_mid (m : Mult V) (a b b' c : V) :
    assoc m a (b + b') c = assoc m a b c + assoc m a b' c := by
  simp only [assoc, map_add, LinearMap.add_apply]; abel

theorem assoc_add_right (m : Mult V) (a b c c' : V) :
    assoc m a b (c + c') = assoc m a b c + assoc m a b c' := by
  simp only [assoc, map_add, LinearMap.add_apply]; abel

theorem assoc_smul_left (m : Mult V) (r : ℂ) (a b c : V) :
    assoc m (r • a) b c = r • assoc m a b c := by
  simp only [assoc, map_smul, LinearMap.smul_apply, smul_sub]

theorem assoc_smul_mid (m : Mult V) (r : ℂ) (a b c : V) :
    assoc m a (r • b) c = r • assoc m a b c := by
  simp only [assoc, map_smul, LinearMap.smul_apply, smul_sub]

theorem assoc_smul_right (m : Mult V) (r : ℂ) (a b c : V) :
    assoc m a b (r • c) = r • assoc m a b c := by
  simp only [assoc, map_smul, LinearMap.smul_apply, smul_sub]

theorem assoc_zero_left (m : Mult V) (b c : V) : assoc m 0 b c = 0 := by simp [assoc]
theorem assoc_zero_mid (m : Mult V) (a c : V) : assoc m a 0 c = 0 := by simp [assoc]
theorem assoc_zero_right (m : Mult V) (a b : V) : assoc m a b 0 = 0 := by simp [assoc]

/-- If the associator vanishes on a set, it vanishes on its span. -/
theorem assoc_span_eq_zero {m : Mult V} {s : Set V}
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, assoc m a b c = 0) :
    ∀ a ∈ Submodule.span ℂ s, ∀ b ∈ Submodule.span ℂ s, ∀ c ∈ Submodule.span ℂ s,
      assoc m a b c = 0 := by
  -- first argument
  have h1 : ∀ a ∈ Submodule.span ℂ s, ∀ b ∈ s, ∀ c ∈ s, assoc m a b c = 0 := by
    intro a ha b hb c hc
    induction ha using Submodule.span_induction with
    | mem a ha' => exact h a ha' b hb c hc
    | zero => exact assoc_zero_left m b c
    | add a a' _ _ ha ha' => rw [assoc_add_left, ha, ha', add_zero]
    | smul r a _ ha => rw [assoc_smul_left, ha, smul_zero]
  have h2 : ∀ a ∈ Submodule.span ℂ s, ∀ b ∈ Submodule.span ℂ s, ∀ c ∈ s, assoc m a b c = 0 := by
    intro a ha b hb c hc
    induction hb using Submodule.span_induction with
    | mem b hb' => exact h1 a ha b hb' c hc
    | zero => exact assoc_zero_mid m a c
    | add b b' _ _ hb hb' => rw [assoc_add_mid, hb, hb', add_zero]
    | smul r b _ hb => rw [assoc_smul_mid, hb, smul_zero]
  intro a ha b hb c hc
  induction hc using Submodule.span_induction with
  | mem c hc' => exact h2 a ha b hb c hc'
  | zero => exact assoc_zero_right m a b
  | add c c' _ _ hc hc' => rw [assoc_add_right, hc, hc', add_zero]
  | smul r c _ hc => rw [assoc_smul_right, hc, smul_zero]

/-- If the vectors `P 0 = x, P 1, P 2, …` satisfy `P i · P j = P (i + j + 1)`, then `x` generates an
associative subalgebra. -/
theorem genSubalg_assoc_of_pows (m : Mult V) (x : V) (P : ℕ → V) (h0 : P 0 = x)
    (hmul : ∀ i j, m (P i) (P j) = P (i + j + 1)) :
    ∀ a ∈ genSubalg m x, ∀ b ∈ genSubalg m x, ∀ c ∈ genSubalg m x, assoc m a b c = 0 := by
  have hS : IsSubalgebra m (Submodule.span ℂ (Set.range P)) := by
    apply isSubalgebra_span
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hmul]; exact Submodule.subset_span ⟨_, rfl⟩
  have hx : x ∈ Submodule.span ℂ (Set.range P) := Submodule.subset_span ⟨0, h0⟩
  have hle := genSubalg_le hx hS
  have hz := assoc_span_eq_zero (m := m) (s := Set.range P) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    rw [assoc, hmul, hmul, hmul, hmul, sub_eq_zero]
    congr 1; omega)
  intro a ha b hb c hc
  exact hz a (hle ha) b (hle hb) c (hle hc)

/-! ## Jordan algebras are power-associative -/

section Jordan

variable {n : Mult V}

/-- The powers `x, x², x³, …` (`jpow n x k = x^{k+1}`, `x^{k+2} = x · x^{k+1}`). -/
def jpow (n : Mult V) (x : V) : ℕ → V
  | 0 => x
  | k + 1 => n x (jpow n x k)

/-- The full linearization of the Jordan identity. -/
theorem jordan_lin (hJ : JordanIdentity n) (a b c y : V) :
    n (n (n a b) y) c + n (n (n b a) y) c + n (n (n a c) y) b + n (n (n c a) y) b +
        n (n (n b c) y) a + n (n (n c b) y) a =
      n (n a b) (n y c) + n (n b a) (n y c) + n (n a c) (n y b) + n (n c a) (n y b) +
        n (n b c) (n y a) + n (n c b) (n y a) := by
  have h1 := hJ (a + b + c) y
  have h2 := hJ (a + b) y
  have h3 := hJ (a + c) y
  have h4 := hJ (b + c) y
  have h5 := hJ a y
  have h6 := hJ b y
  have h7 := hJ c y
  simp only [map_add, LinearMap.add_apply] at h1 h2 h3 h4
  linear_combination (norm := module) h1 - h2 - h3 - h4 + h5 + h6 + h7

/-- The operator identity
`L_{(ab)c} = L_{ab}L_c + L_{ca}L_b + L_{bc}L_a - L_aL_cL_b - L_bL_cL_a` of Jordan algebras. -/
theorem jordan_op (hc : IsCommutative n) (hJ : JordanIdentity n) (a b c w : V) :
    n (n (n a b) c) w = n (n a b) (n c w) + n (n c a) (n b w) + n (n b c) (n a w) -
      n a (n c (n b w)) - n b (n c (n a w)) := by
  have lin := jordan_lin hJ a b w c
  have e1 : n (n (n b a) c) w = n (n (n a b) c) w := by rw [hc b a]
  have e2 : n (n (n a w) c) b = n b (n c (n a w)) := by rw [hc (n (n a w) c) b, hc (n a w) c]
  have e3 : n (n (n w a) c) b = n b (n c (n a w)) := by
    rw [hc (n (n w a) c) b, hc (n w a) c, hc w a]
  have e4 : n (n (n b w) c) a = n a (n c (n b w)) := by rw [hc (n (n b w) c) a, hc (n b w) c]
  have e5 : n (n (n w b) c) a = n a (n c (n b w)) := by
    rw [hc (n (n w b) c) a, hc (n w b) c, hc w b]
  have e6 : n (n b a) (n c w) = n (n a b) (n c w) := by rw [hc b a]
  have e7 : n (n a w) (n c b) = n (n b c) (n a w) := by rw [hc (n a w) (n c b), hc c b]
  have e8 : n (n w a) (n c b) = n (n b c) (n a w) := by
    rw [hc (n w a) (n c b), hc c b, hc w a]
  have e9 : n (n b w) (n c a) = n (n c a) (n b w) := hc _ _
  have e10 : n (n w b) (n c a) = n (n c a) (n b w) := by rw [hc (n w b) (n c a), hc w b]
  linear_combination (norm := module) (1 / 2 : ℂ) • lin - (1 / 2 : ℂ) • (e1 + e2 + e3 + e4 + e5) +
    (1 / 2 : ℂ) • (e6 + e7 + e8 + e9 + e10)

theorem jpow_succ_comm (hc : IsCommutative n) (x : V) (k : ℕ) :
    n (jpow n x k) x = jpow n x (k + 1) := hc _ _

/-- The recursion `L_{x^{k+3}} = 2L_{x^{k+2}}L_x + L_{x²}L_{x^{k+1}} - L_{x^{k+1}}L_x² - L_x²L_{x^{k+1}}`. -/
theorem jpow_rec (hc : IsCommutative n) (hJ : JordanIdentity n) (x : V) (k : ℕ) :
    n (jpow n x (k + 2)) = n (jpow n x (k + 1)) * n x + n (jpow n x (k + 1)) * n x +
      n (jpow n x 1) * n (jpow n x k) - n (jpow n x k) * n x * n x -
        n x * n x * n (jpow n x k) := by
  ext w
  have h := jordan_op hc hJ (jpow n x k) x x w
  have hk : n (n (jpow n x k) x) x = jpow n x (k + 2) := by
    rw [jpow_succ_comm hc, jpow_succ_comm hc]
  have hk' : n x (jpow n x k) = jpow n x (k + 1) := rfl
  rw [hk, jpow_succ_comm hc, hk'] at h
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply]
  rw [h]
  rfl

/-- `L_x` and `L_{x²}` commute. -/
theorem jordan_comm_x_sq (hc : IsCommutative n) (hJ : JordanIdentity n) (x : V) :
    n x * n (jpow n x 1) = n (jpow n x 1) * n x := by
  ext y
  simp only [mul_apply_eq_comp]
  have h := hJ x y
  rw [hc (n (n x x) y) x, hc y x] at h
  exact h

/-- Every subalgebra of `End V` containing `L_x` and `L_{x²}` contains all `L_{x^k}`. -/
theorem jpow_mem (hc : IsCommutative n) (hJ : JordanIdentity n) (x : V)
    (T : Subalgebra ℂ (Module.End ℂ V)) (h0 : n x ∈ T) (h1 : n (jpow n x 1) ∈ T) :
    ∀ k, n (jpow n x k) ∈ T
  | 0 => h0
  | 1 => h1
  | k + 2 => by
    rw [jpow_rec hc hJ x k]
    have hk := jpow_mem hc hJ x T h0 h1 k
    have hk1 := jpow_mem hc hJ x T h0 h1 (k + 1)
    refine sub_mem (sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
    · exact mul_mem hk1 h0
    · exact mul_mem hk1 h0
    · exact mul_mem h1 hk
    · exact mul_mem (mul_mem hk h0) h0
    · exact mul_mem (mul_mem h0 h0) hk

/-- All `L_{x^k}` commute with `L_x`. -/
theorem jpow_comm_x (hc : IsCommutative n) (hJ : JordanIdentity n) (x : V) (k : ℕ) :
    n x * n (jpow n x k) = n (jpow n x k) * n x := by
  have hcomm := jordan_comm_x_sq hc hJ x
  have hmem := jpow_mem hc hJ x (Subalgebra.centralizer ℂ {n x, n (jpow n x 1)})
    (by
      rw [Subalgebra.mem_centralizer_iff]
      rintro g (rfl | rfl)
      · rfl
      · exact hcomm.symm)
    (by
      rw [Subalgebra.mem_centralizer_iff]
      rintro g (rfl | rfl)
      · exact hcomm
      · rfl) k
  rw [Subalgebra.mem_centralizer_iff] at hmem
  exact hmem (n x) (Set.mem_insert _ _)

/-- `x^{i+1} x^{j+1} = x^{i+j+2}` in a Jordan algebra. -/
theorem jpow_mul (hc : IsCommutative n) (hJ : JordanIdentity n) (x : V) (i : ℕ) :
    ∀ j, n (jpow n x i) (jpow n x j) = jpow n x (i + j + 1)
  | 0 => by show n (jpow n x i) x = _; rw [jpow_succ_comm hc]
  | j + 1 => by
    have h := congrArg (fun f : Module.End ℂ V => f (jpow n x j)) (jpow_comm_x hc hJ x i)
    simp only [mul_apply_eq_comp] at h
    show n (jpow n x i) (n x (jpow n x j)) = jpow n x (i + (j + 1) + 1)
    rw [← h, jpow_mul hc hJ x i j]
    rfl

/-- **A Jordan algebra is power-associative.** -/
theorem IsJordan.isPowerAssociative (h : IsJordan n) : IsPowerAssociative n := fun x =>
  genSubalg_assoc_of_pows n x (jpow n x) rfl (jpow_mul h.1 h.2 x)

end Jordan

/-! ## Noncommutative Jordan algebras are power-associative -/

theorem bracket_antisymm (m : Mult V) (a b : V) : bracket m a b = -bracket m b a := by
  simp [bracket_apply]

/-- **Noncommutative Jordan ⊂ power-associative**, for arbitrary complex algebras. -/
theorem IsNoncommJordan.isPowerAssociative {m : Mult V} (h : IsNoncommJordan m) :
    IsPowerAssociative m := by
  intro x
  have hf := h.1
  have hJ : IsJordan (symm m) := (popov_general hf).1 h
  set n := symm m with hn
  -- `[x, x^k] = 0`
  have hx : ∀ k, bracket m x (jpow n x k) = 0 := by
    intro k
    induction k with
    | zero => exact bracket_self m x
    | succ k ih =>
      show bracket m x (symm m x (jpow n x k)) = 0
      rw [hf.bracket_symm, bracket_self, ih, map_zero, LinearMap.zero_apply, map_zero, add_zero]
  -- `[x^i, x^j] = 0`
  have hxx : ∀ i j, bracket m (jpow n x i) (jpow n x j) = 0 := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      intro j
      show bracket m (symm m x (jpow n x i)) (jpow n x j) = 0
      rw [bracket_antisymm, hf.bracket_symm, bracket_antisymm m (jpow n x j) x, hx,
        bracket_antisymm m (jpow n x j) (jpow n x i), ih]
      simp
  apply genSubalg_assoc_of_pows m x (jpow n x) rfl
  intro i j
  rw [mul_eq_symm_add_bracket, hxx, smul_zero, add_zero]
  exact jpow_mul hJ.1 hJ.2 x i j

end UnitalAlgebras3
