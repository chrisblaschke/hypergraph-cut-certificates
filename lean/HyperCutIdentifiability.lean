import Mathlib

/-!
# Hypergraph cut identifiability

The vertex type can be `Fin m` or any type with decidable equality. All
polynomials have real coefficients, indexed by subsets of a finite active
universe `U`. Only indices in `U.powerset` are read. The interval DP uses
the vertices of `Fin m` in order and counts the constant in both budgets.
-/

/-! ## Multilinear coefficient arrays -/

/-! Coefficient arrays are read only on the powerset of the active vertex set `U`.
This makes deletion of a coordinate a restriction, with no reindexing. -/
namespace HyperCut
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]
abbrev Poly (ι : Type*) := Finset ι → ℝ

def eval (U : Finset ι) (P : Poly ι) (x : ι → ℝ) : ℝ :=
  ∑ T ∈ U.powerset, P T * ∏ i ∈ T, x i

/-- Expanding each product of `(1-xᵢ)` gives the sign of the *retained* set. -/
def reflect (U : Finset ι) (P : Poly ι) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * ∑ T ∈ U.powerset, if S ⊆ T then P T else 0

theorem eval_reflect (U : Finset ι) (P : Poly ι) (x : ι → ℝ) :
    eval U (reflect U P) x = eval U P (fun i => 1 - x i) := by
  classical
  unfold eval reflect
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [show (∏ i ∈ T, (1 - x i)) = ∑ S ∈ T.powerset, ∏ i ∈ S, -x i by
    simpa only [sub_eq_add_neg] using (prod_one_add (f := fun i => -x i) T)]
  rw [mul_sum, ← sum_subset (powerset_mono.mpr (mem_powerset.mp hT)) (f := fun S =>
    (-1 : ℝ)^S.card * (if S ⊆ T then P T else 0) * ∏ i ∈ S, x i) (by
      intro S _ hn; simp [mem_powerset.mpr.mt hn])]
  apply sum_congr rfl
  intro S hS
  simp [mem_powerset.mp hS, prod_neg, mul_left_comm, mul_comm]

def high (i : ι) (P : Poly ι) : Poly ι := fun T => P (insert i T)

def mass {M : Type*} [AddCommMonoid M] (q : ℝ → M) (U : Finset ι) (P : Poly ι) :=
  ∑ T ∈ U.powerset, q (P T)

theorem mass_split {M : Type*} [AddCommMonoid M] (q : ℝ → M) {U : Finset ι}
    {i : ι} (hi : i ∉ U) (P : Poly ι) :
    mass q (insert i U) P = mass q U P + mass q U (high i P) :=
  sum_powerset_insert hi _

theorem refl_low {U S : Finset ι} {i : ι} (hi : i ∉ U) (hS : S ⊆ U) (P : Poly ι) :
    reflect (insert i U) P S = reflect U (P + high i P) S := by
  unfold reflect
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro T _
  have hn : i ∉ S := fun h => hi (hS h)
  have he : S ⊆ insert i T ↔ S ⊆ T := by
    constructor
    · intro h j hj; exact (mem_insert.mp (h hj)).resolve_left (fun e => hn (e ▸ hj))
    · exact fun h => h.trans (subset_insert _ _)
  by_cases h : S ⊆ T <;> simp [he, h, high]

theorem refl_high {U S : Finset ι} {i : ι} (hi : i ∉ U) (hS : S ⊆ U) (P : Poly ι) :
    reflect (insert i U) P (insert i S) = -reflect U (high i P) S := by
  have hn : i ∉ S := fun h => hi (hS h)
  unfold reflect
  rw [card_insert_of_notMem hn, pow_succ, sum_powerset_insert hi]
  have hz : (∑ T ∈ U.powerset, if insert i S ⊆ T then P T else 0) = 0 := by
    apply sum_eq_zero; intro T hT
    exact if_neg fun h => hi (mem_powerset.mp hT (h (mem_insert_self _ _)))
  rw [hz, zero_add]
  have he (T : Finset ι) : insert i S ⊆ insert i T ↔ S ⊆ T := by
    rw [insert_subset_iff]; simp only [mem_insert_self, true_and]
    constructor
    · intro h j hj; exact (mem_insert.mp (h hj)).resolve_left (fun e => hn (e ▸ hj))
    · exact fun h => h.trans (subset_insert _ _)
  simp [he, high]

theorem mass_reflect_split {M : Type*} [AddCommMonoid M] (q : ℝ → M)
    (hq : ∀ x, q (-x) = q x) {U : Finset ι} {i : ι} (hi : i ∉ U) (P : Poly ι) :
    mass q (insert i U) (reflect (insert i U) P) =
      mass q U (reflect U (P + high i P)) + mass q U (reflect U (high i P)) := by
  rw [mass_split q hi]; unfold mass
  congr 1 <;> apply sum_congr rfl <;> intro S hS
  · rw [refl_low hi (mem_powerset.mp hS)]
  · rw [high, refl_high hi (mem_powerset.mp hS), hq]

theorem reflect_add (U : Finset ι) (P Q : Poly ι) : reflect U (P+Q) = reflect U P + reflect U Q := by
  funext S; simp only [reflect, Pi.add_apply, ← mul_add, ← sum_add_distrib]
  congr 1; apply sum_congr rfl; intro T _; split <;> simp

theorem reflect_neg (U : Finset ι) (P : Poly ι) : reflect U (-P) = -reflect U P := by
  funext S; simp only [reflect, Pi.neg_apply, ← mul_neg, ← sum_neg_distrib]
  congr 1; apply sum_congr rfl; intro T _; split <;> simp

def support (U : Finset ι) (P : Poly ι) := U.powerset.filter (fun T => P T ≠ 0)
abbrev sparsity (U : Finset ι) (P : Poly ι) := (support U P).card
abbrev nz (x : ℝ) : ℕ := if x = 0 then 0 else 1
abbrev l1Norm (U : Finset ι) (P : Poly ι) := mass abs U P

omit [DecidableEq ι] in
theorem nz_mass (U : Finset ι) (P : Poly ι) : mass nz U P = sparsity U P := by
  classical
  have h (x : ℝ) : nz x = (if x ≠ 0 then 1 else 0) := by by_cases hx : x=0 <;> simp [nz, hx]
  unfold mass sparsity support
  simp_rw [h (P _)]
  exact sum_boole _ _

omit [DecidableEq ι] in
theorem mass_triangle {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    (q : ℝ → M) (hq : ∀ x y, q (x+y) ≤ q x + q y) (U : Finset ι) (P Q : Poly ι) :
    mass q U (P+Q) ≤ mass q U P + mass q U Q := by
  unfold mass; rw [← sum_add_distrib]; exact sum_le_sum fun T _ => hq (P T) (Q T)

theorem mass_recover {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    (q : ℝ → M) (ha : ∀ x y, q (x+y) ≤ q x + q y) (hn : ∀ x, q (-x) = q x)
    (U : Finset ι) (P Q : Poly ι) :
    mass q U (reflect U P) ≤ mass q U (reflect U (P+Q)) + mass q U (reflect U Q) := by
  have h := mass_triangle q ha U (reflect U (P+Q)) (-reflect U Q)
  rw [reflect_add, add_neg_cancel_right] at h
  rw [reflect_add]; simpa [mass, hn] using h

end
end HyperCut

/-! ## The upper Möbius formula -/

namespace HyperCut
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- In the upper Möbius convention, the input to the transform is the signed
array `(-1)^|T| P(T)`. Omitting that sign would not give `P(1-x)`. -/
theorem reflect_mobius (U : Finset ι) (P : Poly ι) (S : Finset ι) :
    reflect U P S = ∑ T ∈ U.powerset.filter (S ⊆ ·),
      (-1 : ℝ)^(T.card-S.card) * ((-1)^T.card * P T) := by
  rw [reflect, mul_sum, sum_filter]; apply sum_congr rfl; intro T _
  split_ifs with h
  · have he : T.card = S.card + (T.card-S.card) := by have := card_le_card h; omega
    have hs : (-1 : ℝ)^(T.card-S.card) * (-1)^T.card = (-1)^S.card := by
      conv_lhs => rhs; rw [he, pow_add]
      rw [mul_left_comm, ← mul_pow]; norm_num
    rw [← mul_assoc, hs]
  · exact mul_zero _
end
end HyperCut

/-! ## Reflection bounds -/

namespace HyperCut
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

private theorem erase_sub {i : ι} {E U : Finset ι} (h : E ⊆ insert i U) : E.erase i ⊆ U :=
  fun _ hj => (mem_insert.mp (h (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1

theorem nz_neg (x : ℝ) : nz (-x) = nz x := by simp [nz]
theorem nz_add (x y : ℝ) : nz (x+y) ≤ nz x + nz y := by
  by_cases h : x = 0
  · simp [h, nz]
  · simp only [nz, if_neg h]; split <;> omega

omit [DecidableEq ι] in
theorem sparsity_add (U : Finset ι) (P Q : Poly ι) :
    sparsity U (P+Q) ≤ sparsity U P + sparsity U Q := by
  simpa only [nz_mass] using mass_triangle nz nz_add U P Q

/-- Coefficientwise form; no maximality assumption on the nonzero coefficient. -/
theorem sparsity_at (U E : Finset ι) (P : Poly ι) (hE : E ⊆ U) (hne : P E ≠ 0) :
    2 ^ E.card ≤ sparsity U P * sparsity U (reflect U P) := by
  simp only [← nz_mass]
  induction U using Finset.induction_on generalizing E P with
  | empty =>
    have := subset_empty.mp hE; subst E; simp [mass, reflect, nz, hne]
  | @insert i U hi ih =>
    let W := high i P
    rw [mass_split nz hi, mass_reflect_split nz nz_neg hi]
    change _ ≤ (mass nz U P + mass nz U W) * (mass nz U (reflect U (P+W)) + mass nz U (reflect U W))
    have hl := mass_recover nz nz_add nz_neg U P W
    have hr := mass_triangle nz nz_add U P W
    by_cases h : i ∈ E
    · let D := E.erase i
      have hd : D ⊆ U := erase_sub hE
      have hw : W D ≠ 0 := by simpa [W, high, D, insert_erase h] using hne
      have hc : E.card = D.card + 1 := (card_erase_add_one h).symm
      rw [hc, pow_succ]
      have h1 := ih D W hd hw
      by_cases hz : P D = 0
      · have h2 := ih D (P+W) hd (by simpa [hz] using hw)
        have h3 := Nat.mul_le_mul_right (mass nz U (reflect U (P+W))) hr
        nlinarith only [h1, h2, h3, Nat.zero_le (mass nz U P * mass nz U (reflect U W))]
      · have h2 := ih D P hd hz
        have h3 := Nat.mul_le_mul_left (mass nz U P) hl
        nlinarith only [h1, h2, h3, Nat.zero_le (mass nz U W * mass nz U (reflect U (P+W)))]
    · have hd : E ⊆ U := fun j hj => (mem_insert.mp (hE hj)).resolve_left (fun e => h (e ▸ hj))
      exact (ih E P hd hne).trans (Nat.mul_le_mul (Nat.le_add_right ..) hl)

def degree (U : Finset ι) (P : Poly ι) := (support U P).sup Finset.card

theorem reflection_sparsity (U : Finset ι) (P : Poly ι) (h : (support U P).Nonempty) :
    2 ^ degree U P ≤ sparsity U P * sparsity U (reflect U P) := by
  obtain ⟨E, he, hv⟩ := exists_mem_eq_sup (s := support U P) h Finset.card
  rw [degree, hv]; obtain ⟨hU, hp⟩ := mem_filter.mp he
  exact sparsity_at U E P (mem_powerset.mp hU) hp

omit [DecidableEq ι] in
theorem l1_nonneg (U : Finset ι) (P : Poly ι) : 0 ≤ l1Norm U P := sum_nonneg fun _ _ => abs_nonneg _

theorem reflection_l1 (U E : Finset ι) (P : Poly ι) (hE : E ⊆ U) :
    (5/4 : ℝ)^E.card * (P E)^2 ≤ l1Norm U P * l1Norm U (reflect U P) := by
  induction U using Finset.induction_on generalizing E P with
  | empty =>
    have := subset_empty.mp hE; subst E; simp [mass, reflect, ← sq]
  | @insert i U hi ih =>
    let W := high i P
    rw [l1Norm, mass_split abs hi, l1Norm, mass_reflect_split abs abs_neg hi]
    change _ ≤ (l1Norm U P + l1Norm U W) * (l1Norm U (reflect U (P+W)) + l1Norm U (reflect U W))
    have hl := mass_recover abs abs_add_le abs_neg U P W
    have hr := mass_triangle abs abs_add_le U P W
    by_cases h : i ∈ E
    · let D := E.erase i
      have hd : D ⊆ U := erase_sub hE
      have hw : P E = W D := by simp [W, high, D, insert_erase h]
      rw [(card_erase_add_one h).symm, pow_succ, hw]
      -- The high slice pays one induction bound. One of the two low slices
      -- has coefficient magnitude at least half as large and pays another quarter.
      have h1 := ih D W hd
      have ht : |W D| ≤ |P D| + |(P+W) D| := by
        simpa [add_comm, Pi.add_apply] using abs_sub ((P+W) D) (P D)
      have hk : 0 ≤ (5/4 : ℝ)^D.card := by positivity
      have aux (z : ℝ) (hz : |W D| ≤ 2 * |z|) :
          (5/4 : ℝ)^D.card * (W D)^2 ≤ 4 * ((5/4 : ℝ)^D.card * z^2) := by
        have hs := mul_self_le_mul_self (abs_nonneg _) hz
        have hs' : (W D)^2 ≤ 4 * z^2 := by nlinarith only [hs, sq_abs (W D), sq_abs z]
        linarith only [mul_le_mul_of_nonneg_left hs' hk]
      by_cases hz : |W D| ≤ 2 * |P D|
      · have h2 := ih D P hd
        have h3 := mul_le_mul_of_nonneg_left hl (l1_nonneg U P)
        have h4 := mul_nonneg (l1_nonneg U W) (l1_nonneg U (reflect U (P+W)))
        nlinarith only [h1, h2, h3, h4, aux _ hz]
      · have h2 := ih D (P+W) hd
        have h3 := mul_le_mul_of_nonneg_right hr (l1_nonneg U (reflect U (P+W)))
        have h4 := mul_nonneg (l1_nonneg U P) (l1_nonneg U (reflect U W))
        nlinarith only [h1, h2, h3, h4, aux ((P+W) D) (by linarith only [ht, hz])]
    · have hd : E ⊆ U := fun j hj => (mem_insert.mp (hE hj)).resolve_left (fun e => h (e ▸ hj))
      exact (ih E P hd).trans (mul_le_mul (le_add_of_nonneg_right (l1_nonneg U W)) hl
        (l1_nonneg U _) (add_nonneg (l1_nonneg U _) (l1_nonneg U _)))

end
end HyperCut

/-! ## Boolean evaluation and cut identifiability -/

namespace HyperCut
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def bit (S : Finset ι) (i : ι) : ℝ := if i ∈ S then 1 else 0

theorem prod_bit (T S : Finset ι) : (∏ i ∈ T, bit S i) = if T ⊆ S then 1 else 0 := by
  by_cases h : T ⊆ S
  · rw [if_pos h]; exact prod_eq_one fun _ hi => if_pos (h hi)
  · obtain ⟨i, hi, hs⟩ := not_subset.mp h
    rw [if_neg h]; exact prod_eq_zero hi (if_neg hs)

theorem prod_one_sub_bit (T S : Finset ι) : (∏ i ∈ T, (1-bit S i)) =
    if Disjoint T S then 1 else 0 := by
  by_cases h : Disjoint T S
  · rw [if_pos h]; apply prod_eq_one; intro i hi; simp [bit, disjoint_left.mp h hi]
  · obtain ⟨i, hi, hs⟩ := not_disjoint_iff.mp h
    rw [if_neg h]; exact prod_eq_zero hi (by simp [bit, hs])

def delta (e S : Finset ι) : ℝ := if Disjoint e S ∨ e ⊆ S then 0 else 1

def cut (U : Finset ι) (w : Poly ι) (S : Finset ι) : ℝ :=
  ∑ e ∈ U.powerset, w e * delta e S

theorem delta_eq (e S : Finset ι) (he : e.Nonempty) : delta e S =
    1 - (∏ i ∈ e, bit S i) - (∏ i ∈ e, (1-bit S i)) := by
  rw [prod_bit, prod_one_sub_bit]; unfold delta
  have h : ¬(Disjoint e S ∧ e ⊆ S) := fun ⟨hd, hs⟩ =>
    let ⟨i, hi⟩ := he; disjoint_left.mp hd hi (hs hi)
  split_ifs <;> norm_num <;> tauto

theorem cut_identity (U : Finset ι) (w : Poly ι) (S : Finset ι) (h : w ∅ = 0) :
    cut U w S = (∑ e ∈ U.powerset, w e) - eval U w (bit S) - eval U (reflect U w) (bit S) := by
  rw [eval_reflect]; unfold cut eval; rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro e _; rcases e.eq_empty_or_nonempty with rfl | he
  · simp [h]
  · rw [delta_eq e S he]; ring

omit [DecidableEq ι] in
theorem eval_add (U : Finset ι) (P Q : Poly ι) (x : ι → ℝ) :
    eval U (P+Q) x = eval U P x + eval U Q x := by simp [eval, add_mul, sum_add_distrib]

omit [DecidableEq ι] in
theorem eval_sub (U : Finset ι) (P Q : Poly ι) (x : ι → ℝ) :
    eval U (P-Q) x = eval U P x - eval U Q x := by simp [eval, sub_mul, sum_sub_distrib]

theorem eval_cube (U S : Finset ι) (h : S ⊆ U) (P : Poly ι) :
    eval U P (bit S) = ∑ e ∈ S.powerset, P e := by
  simp only [eval, prod_bit, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]; congr 1; ext e
  simp only [mem_filter, mem_powerset]; exact ⟨And.right, fun he => ⟨he.trans h, he⟩⟩

theorem cube_injective (U : Finset ι) (P Q : Poly ι)
    (h : ∀ S ⊆ U, eval U P (bit S) = eval U Q (bit S)) (E : Finset ι) (he : E ⊆ U) : P E = Q E := by
  induction E using Finset.strongInductionOn
  rename_i E ih
  · have hv := h E he
    rw [eval_cube U E he, eval_cube U E he, ← sub_eq_zero, ← sum_sub_distrib] at hv
    rw [sum_eq_single E] at hv
    · exact sub_eq_zero.mp hv
    · intro T hT ht; exact sub_eq_zero.mpr (ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hT, ht⟩)
        ((mem_powerset.mp hT).trans he))
    · simp

def scalar (c : ℝ) (T : Finset ι) : ℝ := if T = ∅ then c else 0

omit [DecidableEq ι] in
theorem sparsity_sub (U : Finset ι) (P Q : Poly ι) :
    sparsity U (P-Q) ≤ sparsity U P + sparsity U Q := by
  have hn : sparsity U (-Q) = sparsity U Q := by simp [sparsity, support]
  simpa [sub_eq_add_neg, hn] using sparsity_add U P (-Q)

/-- Weights outside the nonloop domain are extended by zero. -/
theorem sparse_cut_ambiguity (U : Finset ι) (w₁ w₂ : Poly ι) (B : ℕ)
    (hn₁ : ∀ e ⊆ U, 0 ≤ w₁ e) (hn₂ : ∀ e ⊆ U, 0 ≤ w₂ e)
    (hl₁ : ∀ e ⊆ U, e.card < 2 → w₁ e = 0) (hl₂ : ∀ e ⊆ U, e.card < 2 → w₂ e = 0)
    (hs₁ : (U.powerset.filter (fun e => 0 < w₁ e)).card ≤ B)
    (hs₂ : (U.powerset.filter (fun e => 0 < w₂ e)).card ≤ B)
    (hc : ∀ S ⊆ U, cut U w₁ S = cut U w₂ S) (E : Finset ι) (he : E ⊆ U)
    (hr : 2 * B * (2 * B + 1) < 2 ^ E.card) : w₁ E = w₂ E := by
  let P := w₁ - w₂
  let k := ∑ e ∈ U.powerset, P e
  have hP : P ∅ = 0 := sub_eq_zero.mpr (by rw [hl₁ ∅ (empty_subset _) (by simp), hl₂ ∅ (empty_subset _) (by simp)])
  have hcut (S : Finset ι) (hS : S ⊆ U) : cut U P S = 0 := by
    simpa [cut, P, sub_mul, sum_sub_distrib] using sub_eq_zero.mpr (hc S hS)
  have hrp (T : Finset ι) (ht : T ⊆ U) : reflect U P T = ((scalar k : Poly ι) - P) T := by
    apply cube_injective U _ _ _ _ ht
    intro S hs
    have h := cut_identity U P S hP
    rw [hcut S hs] at h
    rw [eval_sub, eval_cube U S hs (scalar k)]
    simpa [scalar, k] using (show eval U (reflect U P) (bit S) = k - eval U P (bit S) by dsimp [k]; linarith only [h])
  have count (w : Poly ι) (hn : ∀ e ⊆ U, 0 ≤ w e) :
      support U w = U.powerset.filter (fun e => 0 < w e) := by
    ext e; simp only [support, mem_filter, mem_powerset]; exact and_congr_right fun he => (hn e he).lt_iff_ne'.symm
  have hp : sparsity U P ≤ 2 * B := by
    have h := sparsity_sub U w₁ w₂; unfold sparsity at h ⊢; rw [count _ hn₁, count _ hn₂] at h
    change (support U (w₁-w₂)).card ≤ _; omega
  have hq : sparsity U (reflect U P) ≤ 2 * B + 1 := by
    have h : support U (reflect U P) ⊆ insert ∅ (support U P) := by
      intro T hT; obtain ⟨ht, hn⟩ := mem_filter.mp hT; rw [hrp T (mem_powerset.mp ht)] at hn
      by_cases h : T = ∅
      · simp [h]
      · exact mem_insert_of_mem (mem_filter.mpr ⟨ht, by simpa [scalar, h] using hn⟩)
    exact (card_le_card h).trans ((card_insert_le ..).trans (Nat.add_le_add_right hp 1))
  by_contra h
  exact (not_le.mpr hr) ((sparsity_at U E P he (sub_ne_zero.mpr h)).trans (Nat.mul_le_mul hp hq))

end
end HyperCut

/-! ## Closed interval arithmetic -/

namespace HyperCut
noncomputable section

/-- These are all the shapes produced by the recursion: half-lines never occur. -/
inductive Interval where
  | bot | top | closed (lo hi : ℝ) (valid : lo ≤ hi)
namespace Interval

def carrier : Interval → Set ℝ
  | bot => fun _ => False
  | top => fun _ => True
  | closed l u _ => fun x => l ≤ x ∧ x ≤ u

instance : Membership ℝ Interval := ⟨carrier⟩

def point (v : ℝ) := closed v v le_rfl
@[simp] theorem mem_point {v x : ℝ} : x ∈ point v ↔ x = v := by
  change _ ≤ _ ∧ _ ≤ _ ↔ _; exact ⟨fun h => le_antisymm h.2 h.1, by rintro rfl; exact ⟨le_rfl, le_rfl⟩⟩

def hull : Interval → Interval → Interval
  | bot, b => b
  | a, bot => a
  | top, _ | _, top => top
  | closed l u h, closed r s _ => closed (min l r) (max u s) ((min_le_left ..).trans (h.trans (le_max_left ..)))

def meet : Interval → Interval → Interval
  | bot, _ | _, bot => bot
  | top, b => b
  | a, top => a
  | closed l u _, closed r s _ => if h : max l r ≤ min u s then closed _ _ h else bot

def diff : Interval → Interval → Interval
  | bot, _ | _, bot => bot
  | top, _ | _, top => top
  | closed l u h, closed r s k => closed (l-s) (u-r) (sub_le_sub h k)

@[simp] theorem mem_meet {a b : Interval} {x : ℝ} : x ∈ meet a b ↔ x ∈ a ∧ x ∈ b := by
  cases a <;> cases b <;> simp [meet, Membership.mem, carrier]
  split <;> grind [carrier]

/-- Minkowski subtraction, including the cases with an empty or unbounded input. -/
theorem mem_diff {a b : Interval} {x : ℝ} : x ∈ diff a b ↔ ∃ w ∈ a, ∃ v ∈ b, x = w-v := by
  cases a <;> cases b <;> simp [diff, Membership.mem, carrier]
  case top.top => exact ⟨x, 0, by ring⟩
  case top.closed l u h => exact ⟨x+l, l, ⟨le_rfl,h⟩, by ring⟩
  case closed.top l u h => exact ⟨l, ⟨le_rfl,h⟩, l-x, by ring⟩
  rename_i l u h r s k
  constructor
  · rintro ⟨hl, hu⟩
    refine ⟨max l (x+r), ⟨le_max_left .., max_le h (by linarith)⟩, max l (x+r)-x, ⟨?_, ?_⟩, by ring⟩
    · linarith only [le_max_right l (x+r)]
    · rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)
  · rintro ⟨w, ⟨hw, hw'⟩, v, ⟨hv, hv'⟩, rfl⟩; constructor <;> linarith

theorem mem_hull_left {a b : Interval} {x : ℝ} (hx : x ∈ a) : x ∈ hull a b := by
  cases a <;> cases b <;> simp_all [hull, Membership.mem, carrier]

theorem mem_hull_right {a b : Interval} {x : ℝ} (hx : x ∈ b) : x ∈ hull a b := by
  cases a <;> cases b <;> simp_all [hull, Membership.mem, carrier]

def join : List Interval → Interval
  | [] => bot
  | a :: as => hull a (join as)

theorem mem_join {as : List Interval} {a : Interval} (ha : a ∈ as) {x : ℝ} (hx : x ∈ a) : x ∈ join as := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact mem_hull_left hx
    · exact mem_hull_right (ih ht)

def Live (a : Interval) := ∃ x : ℝ, x ∈ a

theorem live_join {as : List Interval} (h : Live (join as)) : ∃ a ∈ as, Live a := by
  induction as with
  | nil => exact False.elim (by simp [join, Live, Membership.mem, carrier] at h)
  | cons b bs ih =>
    by_cases hb : Live b
    · exact ⟨b, .head _, hb⟩
    · have he : b = bot := by
        cases b with
        | bot => rfl
        | top => exact (hb ⟨0,trivial⟩).elim
        | closed l u hl => exact (hb ⟨l, le_rfl, hl⟩).elim
      subst b; obtain ⟨a, ha, hv⟩ := ih h; exact ⟨a, .tail _ ha, hv⟩

private theorem forced_shape (a : Interval) {v : ℝ} (ha : ∀ x ∈ a, x = v) :
    a = bot ∨ a = point v := by
  cases a with
  | bot => exact .inl rfl
  | top => have h0 := ha 0 trivial; have h1 := ha 1 trivial; linarith
  | closed l u hl =>
    have h1 := ha l ⟨le_rfl, hl⟩
    have h2 := ha u ⟨hl, le_rfl⟩
    subst l; subst u; exact .inr rfl

/-- When every nonempty candidate forces `v`, taking the hull introduces no new value. -/
theorem join_forced {as : List Interval} {v : ℝ} (h : ∀ a ∈ as, ∀ x ∈ a, x = v) :
    ∀ x ∈ join as, x = v := by
  induction as with
  | nil => exact fun _ hx => False.elim hx
  | cons a as ih =>
    have h1 := forced_shape a (h a (.head _))
    have h2 := forced_shape (join as) (ih (fun b hb => h b (.tail _ hb)))
    change ∀ x ∈ hull a (join as), x = v
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1,h2] <;>
      simp [hull, point, Membership.mem, carrier] <;> exact fun _ hl hu => le_antisymm hu hl

theorem eq_point_of_forced {a : Interval} {v : ℝ} (ha : Live a) (h : ∀ x ∈ a, x = v) : a = point v := by
  rcases forced_shape a h with rfl | hv
  · obtain ⟨_, hx⟩ := ha; exact False.elim hx
  · exact hv
end Interval
end
end HyperCut

/-! ## The three-table interval recursion -/

namespace HyperCut
open Finset HyperCut.Interval
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- At dimension zero impose both scalar constraints, including zero budgets. -/
def baseInterval (f : ℝ) (a b : ℕ) :=
  meet (if a=0 then point 0 else top) (if b=0 then point f else top)

def candidates (a b : ℕ) (k : ℕ → ℕ → Interval) : List Interval :=
  (List.range (a+1)).flatMap fun i => (List.range (b+1)).map (k i)

theorem mem_candidates {a b : ℕ} {k : ℕ → ℕ → Interval} {v : Interval} :
    v ∈ candidates a b k ↔ ∃ i ≤ a, ∃ j ≤ b, k i j = v := by
  simp [candidates]

def splitInterval (v w z : Interval) := meet z (diff w v)

/-- The tail of the vertex list is the active universe. On it `f` is the zero
restriction, `high i f` is the one restriction, and their difference is `g`. -/
def solve : List ι → Poly ι → ℕ → ℕ → Interval
  | [], f, a, b => baseInterval (f ∅) a b
  | i :: L, f, a, b =>
    let f1 := high i f
    join (candidates a b fun p q => splitInterval (solve L f (a-p) b)
      (solve L f1 a (b-q)) (solve L (f1-f) p q))

def intervalDP (m : ℕ) (f : Poly (Fin m)) := solve (List.finRange m) f

omit [DecidableEq ι] in
theorem eval_congr {U : Finset ι} (P : Poly ι) {x y : ι → ℝ} (h : ∀ i ∈ U, x i = y i) :
    eval U P x = eval U P y := by
  unfold eval; apply sum_congr rfl; intro T hT; congr 1
  exact prod_congr rfl fun i hi => h i (mem_powerset.mp hT hi)

theorem eval_split {U : Finset ι} {i : ι} (hi : i ∉ U) (P : Poly ι) (x : ι → ℝ) :
    eval (insert i U) P x = eval U P x + x i * eval U (high i P) x := by
  unfold eval; rw [sum_powerset_insert hi, mul_sum]; congr 1; apply sum_congr rfl; intro T hT
  rw [prod_insert (fun h => hi (mem_powerset.mp hT h))]; unfold high; ring

def Represents (U : Finset ι) (f A B : Poly ι) :=
  ∀ S ⊆ U, f S = eval U A (bit S) + eval U B (fun j => 1-bit S j)

theorem represents_split {U : Finset ι} {i : ι} (hi : i ∉ U) {f A B : Poly ι}
    (h : Represents (insert i U) f A B) :
    Represents U f A (B+high i B) ∧ Represents U (high i f) (A+high i A) B ∧
    Represents U (high i f - f) (high i A) (-high i B) := by
  have low : Represents U f A (B+high i B) := by
    intro S hs; have hh := h S (hs.trans (subset_insert ..))
    rw [eval_split hi, eval_split hi] at hh
    have hz : bit S i = 0 := if_neg (fun h => hi (hs h))
    simpa [hz, eval_add, add_assoc] using hh
  have up : Represents U (high i f) (A+high i A) B := by
    intro S hs; have hh := h (insert i S) (insert_subset_insert i hs)
    let x := bit (insert i S)
    have hx (j) (hj : j ∈ U) : x j = bit S j := by
      have hn : j ≠ i := fun e => hi (e ▸ hj); simp [x, bit, hn]
    have hx' (j) (hj : j ∈ U) : 1-x j = 1-bit S j := by rw [hx j hj]
    change _ = eval (insert i U) A x + eval (insert i U) B (fun j => 1-x j) at hh
    rw [eval_split hi, eval_split hi, show x i = 1 by simp [x, bit]] at hh
    change f (insert i S) = _
    simpa only [one_mul, sub_self, zero_mul, add_zero, eval_congr _ hx, eval_congr _ hx', eval_add] using hh
  refine ⟨low, up, ?_⟩; intro S hs
  rw [Pi.sub_apply, up S hs, low S hs, eval_add, eval_add]
  have hn (P : Poly ι) (x : ι → ℝ) : eval U (-P) x = -eval U P x := by simp [eval, sum_neg_distrib]
  rw [hn]; ring

theorem sparsity_split {U : Finset ι} {i : ι} (hi : i ∉ U) (P : Poly ι) :
    sparsity (insert i U) P = sparsity U P + sparsity U (high i P) := by
  simpa only [nz_mass] using mass_split nz hi P

private theorem solve_sound (L : List ι) (hn : L.Nodup) (f A B : Poly ι) (a b : ℕ)
    (hf : Represents L.toFinset f A B) (ha : sparsity L.toFinset A ≤ a) (hb : sparsity L.toFinset B ≤ b) :
    A L.toFinset ∈ solve L f a b := by
  induction L generalizing f A B a b with
  | nil =>
    have hh := hf ∅ (empty_subset _)
    simp [eval] at hh
    change A ∅ ∈ baseInterval (f ∅) a b
    rw [baseInterval, mem_meet]; constructor
    · split_ifs with h
      · rw [mem_point]; by_contra he; simp [sparsity, support, he, h] at ha
      · trivial
    · split_ifs with h
      · rw [mem_point]; have hz : B ∅ = 0 := by by_contra he; simp [sparsity, support, he, h] at hb
        linarith
      · trivial
  | cons i L ih =>
    let U := L.toFinset
    have hi : i ∉ U := by simpa [U] using (List.nodup_cons.mp hn).1
    have hn' := (List.nodup_cons.mp hn).2
    simp only [List.toFinset_cons] at hf ha hb ⊢
    change Represents (insert i U) f A B at hf
    obtain ⟨h0,h1,hg⟩ := represents_split hi hf
    change sparsity (insert i U) A ≤ a at ha
    change sparsity (insert i U) B ≤ b at hb
    rw [sparsity_split hi] at ha hb
    let p := sparsity U (high i A)
    let q := sparsity U (high i B)
    have h0' := ih hn' _ _ _ (a-p) b h0 (by dsimp [p,U] at *; omega) ((sparsity_add ..).trans hb)
    have h1' := ih hn' _ _ _ a (b-q) h1 ((sparsity_add ..).trans ha) (by dsimp [q,U] at *; omega)
    have hg' := ih hn' _ _ _ p q hg le_rfl (by simp [sparsity, support, q, U])
    apply mem_join (mem_candidates.mpr ⟨p, by dsimp [p]; omega, q, by dsimp [q]; omega, rfl⟩)
    apply mem_meet.mpr; refine ⟨hg', mem_diff.mpr ⟨_, h1', _, h0', ?_⟩⟩
    change high i A U = (A U + high i A U) - A U; ring

theorem intervalDP_sound (m : ℕ) (f A B : Poly (Fin m)) (a b : ℕ)
    (hf : ∀ S, f S = eval univ A (bit S) + eval univ (reflect univ B) (bit S))
    (ha : sparsity univ A ≤ a) (hb : sparsity univ B ≤ b) : A univ ∈ intervalDP m f a b := by
  have he : (List.finRange m).toFinset = univ := by ext; simp
  rw [← he] at ha hb ⊢
  apply solve_sound _ (List.nodup_finRange _) _ _ _ _ _ _ ha hb
  rw [he]; intro S _; simpa only [eval_reflect] using hf S

/-- If two surviving splits can supply `x,y`, they force the same value.
The derivative comparison fails only if both restriction comparisons succeed. -/
private theorem solve_cross (L : List ι) (f : Poly ι) (a b c d : ℕ)
    (h : (a+c)*(b+d) < 2^L.length) :
    ∀ x ∈ solve L f a b, ∀ y ∈ solve L f c d, x = y := by
  induction L generalizing f a b c d with
  | nil =>
    simp only [List.length_nil, pow_zero, Nat.lt_one_iff, Nat.mul_eq_zero, Nat.add_eq_zero_iff] at h
    intro x hx y hy; rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (mem_point.mp (mem_meet.mp hx).1).trans (mem_point.mp (mem_meet.mp hy).1).symm
    · exact (mem_point.mp (mem_meet.mp hx).2).trans (mem_point.mp (mem_meet.mp hy).2).symm
  | cons t L ih =>
    let cand (a b : ℕ) (i j : ℕ) := splitInterval (solve L f (a-i) b)
      (solve L (high t f) a (b-j)) (solve L (high t f - f) i j)
    have pairs (A) (hA : A ∈ candidates a b (cand a b)) (C) (hC : C ∈ candidates c d (cand c d))
        (x : ℝ) (hx : x ∈ A) (y : ℝ) (hy : y ∈ C) : x = y := by
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_candidates.mp hA
      obtain ⟨k,hk,l,hl,rfl⟩ := mem_candidates.mp hC
      obtain ⟨hxz, hxd⟩ := mem_meet.mp hx; obtain ⟨hyz, hyd⟩ := mem_meet.mp hy
      by_cases hs : (i+k)*(j+l) < 2^L.length
      · exact ih _ _ _ _ _ hs x hxz y hyz
      · obtain ⟨w,hw,v,hv,rfl⟩ := mem_diff.mp hxd
        obtain ⟨w',hw',v',hv',rfl⟩ := mem_diff.mp hyd
        have ht : (a+c)*(b+d) < 2^L.length * 2 := by simpa [pow_succ] using h
        have hp : a+c = ((a-i)+(c-k))+(i+k) := by omega
        have hq : b+d = ((b-j)+(d-l))+(j+l) := by omega
        have hV : ((a-i)+(c-k))*(b+d) < 2^L.length := by
          rw [hp, add_mul] at ht
          have hh := Nat.mul_le_mul_left (i+k) (show j+l ≤ b+d by omega); omega
        have hW : (a+c)*((b-j)+(d-l)) < 2^L.length := by
          rw [hq, mul_add] at ht
          have hh := Nat.mul_le_mul_right (j+l) (show i+k ≤ a+c by omega); omega
        rw [ih _ _ _ _ _ hW w hw w' hw', ih _ _ _ _ _ hV v hv v' hv']
    change ∀ x ∈ join (candidates a b (cand a b)), ∀ y ∈ join (candidates c d (cand c d)), x=y
    intro x hx y hy
    -- Each hull has a surviving split. Compare all splits on the other side
    -- to this witness before taking either hull; no feasible pair is needed.
    obtain ⟨C,hC,z,hz⟩ := live_join ⟨y,hy⟩
    have hleft := join_forced (fun A hA w hw => pairs A hA C hC w hw z hz)
    obtain ⟨A,hA,w,hw⟩ := live_join ⟨x,hx⟩
    have hright := join_forced (fun D hD u hu => (pairs A hA D hD w hw u hu).symm)
    exact (hleft x hx).trans ((pairs A hA C hC w hw z hz).symm.trans (hright y hy).symm)

theorem intervalDP_separation (m : ℕ) (f : Poly (Fin m)) (a b c d : ℕ)
    (ha : Live (intervalDP m f a b)) (hc : Live (intervalDP m f c d))
    (h : (a+c)*(b+d) < 2^m) :
    ∃ v, intervalDP m f a b = point v ∧ intervalDP m f c d = point v := by
  have hh := solve_cross (List.finRange m) f a b c d (by simpa using h)
  obtain ⟨x,hx⟩ := ha; obtain ⟨y,hy⟩ := hc
  exact ⟨y, eq_point_of_forced ⟨x,hx⟩ (fun z hz => hh z hz y hy),
    eq_point_of_forced ⟨y,hy⟩ (fun z hz => (hh x hx z hz).symm.trans (hh x hx y hy))⟩

end
end HyperCut

/-! ## Walsh coefficients -/

namespace HyperCut
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def signAt (S : Finset ι) (i : ι) : ℝ := if i ∈ S then -1 else 1

def chi (T S : Finset ι) : ℝ := ∏ i ∈ T, signAt S i

theorem chi_comm (T S : Finset ι) : chi T S = chi S T := by
  have h (A B : Finset ι) : chi A B = (-1 : ℝ)^(A ∩ B).card := by
    simp only [chi, signAt, ← prod_filter, prod_const]; congr 2
  rw [h,h,inter_comm]

/-- The coefficient is the actual normalized uniform inner product. -/
def walsh (U : Finset ι) (f : Poly ι) (T : Finset ι) : ℝ :=
  (∑ S ∈ U.powerset, f S * chi T S) / 2^U.card

theorem orthogonal (U T D : Finset ι) (ht : T ⊆ U) (hd : D ⊆ U) :
    (∑ S ∈ U.powerset, chi T S * chi D S) = if T=D then (2:ℝ)^U.card else 0 := by
  have h (S : Finset ι) : chi T S * chi D S = ∏ i ∈ S, signAt T i * signAt D i := by
    rw [chi_comm T, chi_comm D]; exact (prod_mul_distrib).symm
  simp_rw [h]; rw [← prod_one_add]
  by_cases he : T=D
  · subst D; rw [if_pos rfl, ← prod_const]; apply prod_congr rfl; intro i _
    by_cases hi : i ∈ T <;> norm_num [signAt, hi]
  · rw [if_neg he]; have ex : ∃ i ∈ U, ¬(i ∈ T ↔ i ∈ D) := by
      by_contra! hn; apply he; ext i; by_cases hi : i ∈ U
      · exact hn i hi
      · exact iff_of_false (fun h => hi (ht h)) (fun h => hi (hd h))
    obtain ⟨i,hi,hne⟩ := ex; apply prod_eq_zero hi
    by_cases hT : i ∈ T <;> by_cases hD : i ∈ D <;> simp_all [signAt]

def expansion (A : Finset ι) (c : Poly ι) (S : Finset ι) := ∑ T ∈ A.powerset, c T * chi T S

theorem walsh_expansion (U A : Finset ι) (hA : A ⊆ U) (c : Poly ι) (T : Finset ι) (hT : T ⊆ U) :
    walsh U (expansion A c) T = if T ⊆ A then c T else 0 := by
  unfold walsh expansion; simp_rw [sum_mul, mul_assoc]; rw [sum_comm]
  simp_rw [← mul_sum]; have h (D : Finset ι) (hd : D ∈ A.powerset) := orthogonal U D T ((mem_powerset.mp hd).trans hA) hT
  rw [sum_congr rfl (fun D hd => congrArg (c D * ·) (h D hd))]
  simp [mul_ite, mem_powerset, ite_div]

private theorem empty_side (A S : Finset ι) :
    (if Disjoint A S then (1:ℝ) else 0) = (∑ T ∈ A.powerset, chi T S) / 2^A.card := by
  unfold chi; rw [← prod_one_add, eq_div_iff (by positivity)]
  by_cases h : Disjoint A S
  · rw [if_pos h, one_mul, ← prod_const]; apply prod_congr rfl; intro i hi
    norm_num [signAt, disjoint_left.mp h hi]
  · rw [if_neg h, zero_mul]; obtain ⟨i, hi, hs⟩ := not_disjoint_iff.mp h
    exact (prod_eq_zero hi (by simp [signAt, hs])).symm

private theorem full_side (A S : Finset ι) :
    (if A ⊆ S then (1:ℝ) else 0) = (∑ T ∈ A.powerset, (-1)^T.card * chi T S) / 2^A.card := by
  unfold chi; simp_rw [← prod_neg]; rw [← prod_one_add, eq_div_iff (by positivity)]
  by_cases h : A ⊆ S
  · rw [if_pos h, one_mul, ← prod_const]; apply prod_congr rfl; intro i hi
    norm_num [signAt, h hi]
  · rw [if_neg h, zero_mul]; obtain ⟨i, hi, hs⟩ := not_subset.mp h
    exact (prod_eq_zero hi (by simp [signAt, hs])).symm

/-- Equation (1); `2/2^|e|` is `2^(1-|e|)` without truncated natural subtraction. -/
theorem delta_walsh (e S : Finset ι) (he : 2 ≤ e.card) :
    delta e S = 1 - (2 / 2^e.card) * ∑ T ∈ e.powerset.filter (fun T => Even T.card), chi T S := by
  rw [delta_eq e S (card_pos.mp (by omega)), prod_bit, prod_one_sub_bit, empty_side, full_side, sum_filter]
  have h : (∑ T ∈ e.powerset, (-1:ℝ)^T.card * chi T S) + (∑ T ∈ e.powerset, chi T S) =
      2 * ∑ T ∈ e.powerset, (if Even T.card then chi T S else 0) := by
    rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro T _
    rw [neg_one_pow_eq_ite]; split <;> ring
  field_simp; linarith only [h]

def marginal (A : Finset ι) (β : ℝ) (S : Finset ι) : ℝ :=
  (if Disjoint A S then 1 else 0) - β * (if A ⊆ S then 1 else 0)

theorem walsh_marginal (U A T : Finset ι) (hA : A ⊆ U) (hT : T ⊆ U) (β : ℝ) :
    walsh U (marginal A β) T = if T ⊆ A then (1-β*(-1)^T.card)/2^A.card else 0 := by
  have he : marginal A β = expansion A (fun T => (1-β*(-1)^T.card)/2^A.card) := by
    funext S; rw [marginal, empty_side, full_side, expansion, ← mul_div_assoc, mul_sum, ← sub_div, ← sum_sub_distrib, sum_div]
    apply sum_congr rfl; intro T _; ring
  rw [he, walsh_expansion U A hA _ T hT]

theorem walsh_marginal_nonneg (U A T : Finset ι) (hA : A ⊆ U) (hT : T ⊆ U)
    (β : ℝ) (hb : β = 0 ∨ β = 1) : 0 ≤ walsh U (marginal A β) T := by
  rw [walsh_marginal U A T hA hT, neg_one_pow_eq_ite]; rcases hb with rfl|rfl <;> split_ifs <;> positivity

theorem walsh_delta_even (U e T : Finset ι) (he : e ⊆ U) (hr : 2 ≤ e.card)
    (ht : T ⊆ U) (hne : T.Nonempty) (hev : Even T.card) :
    walsh U (delta e) T = if T ⊆ e then -(2/2^e.card) else 0 := by
  let c : Poly ι := fun D => if Even D.card then (2/2^e.card) else 0
  have heq (S : Finset ι) : delta e S = chi ∅ S - expansion e c S := by
    rw [delta_walsh e S hr, sum_filter]; simp only [chi, prod_empty, expansion, mul_sum, c, ite_mul, zero_mul, mul_ite, mul_zero]
  unfold walsh; simp_rw [heq, sub_mul]; rw [sum_sub_distrib, sub_div,
    orthogonal U ∅ T (empty_subset _) ht, if_neg (Ne.symm hne.ne_empty), zero_div]
  change 0 - walsh U (expansion e c) T = _
  rw [walsh_expansion U e he _ T ht]; by_cases h : T ⊆ e <;> simp [h, c, hev]

theorem walsh_cut_even (U : Finset ι) (w : Poly ι) (hl : ∀ e ⊆ U, e.card < 2 → w e = 0)
    (T : Finset ι) (ht : T ⊆ U) (hne : T.Nonempty) (hev : Even T.card) :
    walsh U (cut U w) T = -(∑ e ∈ U.powerset, if T ⊆ e then w e * (2/2^e.card) else 0) := by
  unfold walsh cut; simp_rw [sum_mul, mul_assoc]; rw [sum_comm, sum_div]; simp_rw [← mul_sum, mul_div_assoc]
  rw [← sum_neg_distrib]; apply sum_congr rfl; intro e he
  change w e * walsh U (delta e) T = _
  by_cases hr : 2 ≤ e.card
  · rw [walsh_delta_even U e T (mem_powerset.mp he) hr ht hne hev]; split_ifs <;> ring
  · simp [hl e (mem_powerset.mp he) (by omega)]

theorem walsh_cut_sign (U : Finset ι) (w : Poly ι) (hl : ∀ e ⊆ U, e.card < 2 → w e = 0)
    (hw : ∀ e ⊆ U, 0 ≤ w e) (T : Finset ι) (ht : T ⊆ U) (hne : T.Nonempty) (hev : Even T.card) :
    walsh U (cut U w) T ≤ 0 ∧ (walsh U (cut U w) T < 0 ↔ ∃ e ⊆ U, T ⊆ e ∧ 0 < w e) := by
  rw [walsh_cut_even U w hl T ht hne hev]
  have hn (e : Finset ι) (he : e ∈ U.powerset) : 0 ≤ (if T ⊆ e then w e * (2/2^e.card) else 0 : ℝ) := by
    have := hw e (mem_powerset.mp he); split <;> positivity
  constructor
  · exact neg_nonpos.mpr (sum_nonneg hn)
  · rw [neg_lt_zero, sum_pos_iff_of_nonneg hn]; apply exists_congr; intro e
    by_cases h : T ⊆ e <;> simp [h, mem_powerset, mul_pos_iff_of_pos_right (by positivity : (0:ℝ) < 2/2^e.card)]
end
end HyperCut

/-! ## Kernel dependency audit -/

#print axioms HyperCut.reflect_mobius
#print axioms HyperCut.eval_reflect
#print axioms HyperCut.sparsity_at
#print axioms HyperCut.reflection_sparsity
#print axioms HyperCut.sparse_cut_ambiguity
#print axioms HyperCut.reflection_l1
#print axioms HyperCut.intervalDP_sound
#print axioms HyperCut.intervalDP_separation
#print axioms HyperCut.delta_walsh
#print axioms HyperCut.walsh_delta_even
#print axioms HyperCut.walsh_cut_even
#print axioms HyperCut.walsh_cut_sign
#print axioms HyperCut.walsh_marginal
#print axioms HyperCut.walsh_marginal_nonneg
