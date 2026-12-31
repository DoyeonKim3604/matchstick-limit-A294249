import Mathlib

/-!
# Convergence of the normalized matchstick minimum

This file proves the convergence asked for in Section 6, Question 4 of
Mohan Kolli, "A Lean proof that squares of sides 1 through 47 need exactly
939 matchsticks" (2026), DOI 10.5281/zenodo.25692732.

Theorem Stick.main states convergence with the exponent 3/2 and specifies
the real number as the greatest lower bound of finite grid point costs.
Stick.convergence_to_finite_infimum gives the computable finite test at each size.
See Stick.testCosts for the costs, and Stick.lift_bill for the geometric
inequality. The proof of the classical cyclic difference construction
(Stick.singer) is included. There are no local module dependencies.

The original five lattice definitions are adapted from the statement by
@cenyejinxi in the Open Math Agents project (Apache License 2.0). The
namespace and noncomputability declarations were adjusted. The growth
question is separate from the registered fixed case at 47.
-/

/-!
Common quantities for the growth problem for simultaneous lattice squares
(Section 6, Question 4, in Mohan Kolli, 2026, DOI 10.5281/zenodo.25692732).
-/

namespace Stick

/-- A choice of ordinary representatives that realizes every residue by a difference. -/
def IsCover (m : ℕ) (D : Finset ℕ) : Prop :=
  (∀ d ∈ D, d < m) ∧
    ∀ r : ℕ, r < m → ∃ d ∈ D, ∃ e ∈ D, d + r = e ∨ d + r = e + m

def scale (p a : ℕ) : ℕ := (p ^ a) ^ 2 + p ^ a + 1

noncomputable def normSize (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt (n : ℝ)

end Stick

/-!
We specialize the question on the asymptotic constant to the same lattice model
as the Left to Solve statement for 47. The definitions hEdge, vEdge, perimeter,
edgesUsed and a come from statements/minimum-matchsticks-for-consecutive-squares.lean
by @cenyejinxi, Open Math Agents. Their namespace has been changed.
-/

namespace Stick

def hEdge (i j : ℤ) : Sym2 (ℤ × ℤ) := s((i, j), (i + 1, j))

def vEdge (i j : ℤ) : Sym2 (ℤ × ℤ) := s((i, j), (i, j + 1))

def perimeter (k : ℕ) (x y : ℤ) : Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.range k).image (fun i : ℕ => hEdge (x + i) y) ∪
  (Finset.range k).image (fun i : ℕ => hEdge (x + i) (y + k)) ∪
  (Finset.range k).image (fun i : ℕ => vEdge x (y + i)) ∪
  (Finset.range k).image (fun i : ℕ => vEdge (x + k) (y + i))

def edgesUsed (n : ℕ) (x y : ℕ → ℤ) : Finset (Sym2 (ℤ × ℤ)) :=
  (Finset.Icc 1 n).biUnion (fun k => perimeter k (x k) (y k))

noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ x y : ℕ → ℤ, (edgesUsed n x y).card = m}

/-- Both horizontal sides, including their endpoints, in ordinary coordinates. -/
def rails (k : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.range (k + 1)).image (fun i : ℕ => (x + (i : ℤ), y)) ∪
  (Finset.range (k + 1)).image (fun i : ℕ => (x + (i : ℤ), y + k))

def rows (n : ℕ) (x y : ℕ → ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 n).biUnion (fun k => rails k (x k) (y k))

/-- Count horizontal and vertical supports separately; the latter uses transposed coordinates. -/
def bill (n : ℕ) (x y : ℕ → ℤ) : ℕ :=
  (rows n x y).card + (rows n y x).card

noncomputable def h (n : ℕ) : ℕ := sInf {m : ℕ | ∃ x y : ℕ → ℤ, bill n x y = m}

end Stick

/-!
The count of lattice points on each family of parallel sides differs from
the edge count by at most one per side. Distinct horizontal and vertical
edges stay distinct even as unordered pairs of endpoints.
-/

namespace Stick

open Finset

private def strips (k : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  (range k).image (fun i : ℕ => (x + (i : ℤ), y)) ∪
  (range k).image (fun i : ℕ => (x + (i : ℤ), y + k))

private def starts (n : ℕ) (x y : ℕ → ℤ) : Finset (ℤ × ℤ) :=
  (Icc 1 n).biUnion (fun k => strips k (x k) (y k))

private def flat (z : ℤ × ℤ) := hEdge z.1 z.2
private def upright (z : ℤ × ℤ) := vEdge z.2 z.1

private theorem flat_inj : Function.Injective flat := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [flat, hEdge, Sym2.eq_iff, Prod.mk.injEq] at h
  apply Prod.ext <;> dsimp <;> omega

private theorem upright_inj : Function.Injective upright := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [upright, vEdge, Sym2.eq_iff, Prod.mk.injEq] at h
  apply Prod.ext <;> dsimp <;> omega

private theorem transverse (s t : Finset (ℤ × ℤ)) :
    Disjoint (s.image flat) (t.image upright) := by
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨⟨a,b⟩, _, rfl⟩ := mem_image.mp hu
  obtain ⟨⟨c,d⟩, _, h⟩ := mem_image.mp hv
  simp only [flat, upright, hEdge, vEdge, Sym2.eq_iff, Prod.mk.injEq] at h
  omega

private theorem split_union {α : Type} [DecidableEq α] (s : Finset ℕ)
    (f g : ℕ → Finset α) :
    (s.biUnion fun k => f k ∪ g k) = s.biUnion f ∪ s.biUnion g := by
  ext z
  simp only [mem_biUnion, mem_union]
  constructor
  · rintro ⟨k, hk, hf | hg⟩
    · exact Or.inl ⟨k, hk, hf⟩
    · exact Or.inr ⟨k, hk, hg⟩
  · rintro (⟨k, hk, hf⟩ | ⟨k, hk, hg⟩)
    · exact ⟨k, hk, Or.inl hf⟩
    · exact ⟨k, hk, Or.inr hg⟩

private theorem perimeter_split (k : ℕ) (x y : ℤ) :
    perimeter k x y = (strips k x y).image flat ∪ (strips k y x).image upright := by
  simp only [perimeter, strips, image_union, image_image, Function.comp_def, flat, upright,
    union_assoc]

private theorem card_edges (n : ℕ) (x y : ℕ → ℤ) :
    (edgesUsed n x y).card = (starts n x y).card + (starts n y x).card := by
  have h : edgesUsed n x y =
      (starts n x y).image flat ∪ (starts n y x).image upright := by
    simp only [edgesUsed, starts, perimeter_split, biUnion_image]
    exact split_union _ _ _
  rw [h, card_union_of_disjoint (transverse _ _), card_image_of_injective _ flat_inj,
      card_image_of_injective _ upright_inj]

private theorem row_bounds (n : ℕ) (x y : ℕ → ℤ) :
    (starts n x y).card ≤ (rows n x y).card ∧
    (rows n x y).card ≤ (starts n x y).card + 2*n := by
  let tips := (Icc 1 n).image (fun k => (x k + k, y k)) ∪
              (Icc 1 n).image (fun k => (x k + k, y k + k))
  have hrow : rows n x y = starts n x y ∪ tips := by
    have split (k : ℕ) (a b : ℤ) :
        rails k a b = strips k a b ∪ ({(a + k,b)} ∪ {(a + k,b + k)}) := by
      ext z
      simp only [rails, strips, range_add_one, image_insert, mem_union, mem_insert,
        mem_singleton]
      tauto
    simp only [rows, starts, tips, split]
    rw [split_union, split_union]
    simp only [biUnion_singleton]
  have htips : tips.card ≤ 2*n := by
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add card_image_le card_image_le).trans ?_
    simp only [Nat.card_Icc]
    omega
  rw [hrow]
  exact ⟨card_le_card subset_union_left, (card_union_le _ _).trans (Nat.add_le_add_left htips _)⟩

theorem edge_le (n : ℕ) (x y : ℕ → ℤ) : (edgesUsed n x y).card ≤ bill n x y := by
  rw [card_edges, bill]
  exact Nat.add_le_add (row_bounds n x y).1 (row_bounds n y x).1

theorem bill_le (n : ℕ) (x y : ℕ → ℤ) : bill n x y ≤ (edgesUsed n x y).card + 4*n := by
  rw [card_edges, bill]
  have h := (row_bounds n x y).2
  have h' := (row_bounds n y x).2
  omega

theorem h_attained (n : ℕ) : ∃ x y : ℕ → ℤ, bill n x y = h n := by
  exact Nat.sInf_mem (s := {m : ℕ | ∃ x y : ℕ → ℤ, bill n x y = m})
      ⟨bill n 0 0, 0, 0, rfl⟩

theorem h_bound (n : ℕ) (x y : ℕ → ℤ) : h n ≤ bill n x y := by
  exact Nat.sInf_le (s := {m : ℕ | ∃ x y : ℕ → ℤ, bill n x y = m}) ⟨x,y,rfl⟩

theorem a_attained (n : ℕ) : ∃ x y : ℕ → ℤ, (edgesUsed n x y).card = a n := by
  exact Nat.sInf_mem (s := {m : ℕ | ∃ x y : ℕ → ℤ, (edgesUsed n x y).card = m})
      ⟨(edgesUsed n 0 0).card, 0, 0, rfl⟩

theorem a_bound (n : ℕ) (x y : ℕ → ℤ) : a n ≤ (edgesUsed n x y).card := by
  exact Nat.sInf_le (s := {m : ℕ | ∃ x y : ℕ → ℤ, (edgesUsed n x y).card = m}) ⟨x,y,rfl⟩

theorem a_le_h (n : ℕ) : a n ≤ h n := by
  obtain ⟨x,y,hxy⟩ := h_attained n
  exact ((a_bound n x y).trans (edge_le n x y)).trans_eq hxy

theorem h_le_a (n : ℕ) : h n ≤ a n + 4*n := by
  obtain ⟨x,y,hxy⟩ := a_attained n
  rw [← hxy]
  exact (h_bound n x y).trans (bill_le n x y)

theorem h_mono : Monotone h := by
  intro m n hmn
  obtain ⟨x,y,hxy⟩ := h_attained n
  have rows_le (u v : ℕ → ℤ) : (rows m u v).card ≤ (rows n u v).card :=
    card_le_card (biUnion_subset_biUnion_of_subset_left _ (Icc_subset_Icc_right hmn))
  rw [← hxy]
  exact (h_bound m x y).trans (Nat.add_le_add (rows_le x y) (rows_le y x))

theorem a_mono : Monotone a := by
  intro m n hmn
  obtain ⟨x,y,hxy⟩ := a_attained n
  rw [← hxy]
  exact (a_bound m x y).trans
    (card_le_card (biUnion_subset_biUnion_of_subset_left _ (Icc_subset_Icc_right hmn)))

end Stick

/-!
For side lengths above n/2, their signed lengths give at least n distinct
differences of occupied levels. Each such level contributes more than n/2
points on the corresponding side. Both orientations meet the same bound.
-/

namespace Stick

open Finset

private def longSides (n : ℕ) : Finset ℕ := Icc (n/2 + 1) n

private def levels (n : ℕ) (y : ℕ → ℤ) : Finset ℤ :=
  (longSides n).image y ∪ (longSides n).image fun k => y k + k

private theorem level_count (n : ℕ) (y : ℕ → ℤ) :
    n ≤ (levels n y).card ^ 2 := by
  let K := longSides n
  let U := K.image fun k : ℕ => (k : ℤ)
  let V := K.image fun k : ℕ => -(k : ℤ)
  have hd : Disjoint U V := by
    apply disjoint_left.mpr
    intro z hu hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, he⟩ := mem_image.mp hv
    have h := (mem_Icc.mp hi).1
    omega
  have hcard : n ≤ (U ∪ V).card := by
    rw [card_union_of_disjoint hd]
    have hU : U.card = K.card := card_image_of_injective _ (by
      intro a b he
      exact Int.ofNat_inj.mp he)
    have hV : V.card = K.card := card_image_of_injective _ (by
      intro a b he
      exact_mod_cast neg_inj.mp he)
    rw [hU,hV]
    simp only [K, longSides, Nat.card_Icc]
    omega
  have hb (i : ℕ) (hi : i ∈ K) : y i ∈ levels n y :=
    mem_union.mpr (Or.inl (mem_image_of_mem _ hi))
  have ht (i : ℕ) (hi : i ∈ K) : y i + i ∈ levels n y :=
    mem_union.mpr (Or.inr (mem_image_of_mem (fun k => y k + k) hi))
  have hsub : U ∪ V ⊆
      ((levels n y) ×ˢ (levels n y)).image (fun z => z.1 - z.2) := by
    intro z hz
    rcases mem_union.mp hz with hu|hv
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨(y i + i, y i), mem_product.mpr ⟨ht i hi, hb i hi⟩, by dsimp; ring⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨(y i, y i + i), mem_product.mpr ⟨hb i hi, ht i hi⟩, by dsimp; ring⟩
  rw [sq, ← card_product]
  exact hcard.trans ((card_le_card hsub).trans card_image_le)

private theorem level_rows (n : ℕ) (x y : ℕ → ℤ) :
    (levels n y).card * (n/2 + 1) ≤ (rows n x y).card := by
  have runs (t : ℤ) : ∃ b : ℤ, t ∈ levels n y → ∀ i : ℕ, i < n/2 + 1 →
      (b + i,t) ∈ rows n x y := by
    by_cases ht : t ∈ levels n y
    · rcases mem_union.mp ht with h₁|h₂
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp h₁
        obtain ⟨lo,hi⟩ := mem_Icc.mp hk
        refine ⟨x k,fun _ i hi' => mem_biUnion.mpr
          ⟨k, mem_Icc.mpr ⟨by omega,hi⟩, mem_union.mpr (Or.inl ?_)⟩⟩
        exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp h₂
        obtain ⟨lo,hi⟩ := mem_Icc.mp hk
        refine ⟨x k,fun _ i hi' => mem_biUnion.mpr
          ⟨k, mem_Icc.mpr ⟨by omega,hi⟩, mem_union.mpr (Or.inr ?_)⟩⟩
        exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose b hb using runs
  let encode (z : ℤ × ℕ) := (b z.1 + z.2, z.1)
  have hinj : Function.Injective encode := by
    rintro ⟨s,i⟩ ⟨t,j⟩ heq
    simp only [encode, Prod.mk.injEq] at heq
    obtain ⟨e,rfl⟩ := heq
    have h : i = j := by omega
    rw [h]
  have hs : ((levels n y) ×ˢ range (n/2 + 1)).image encode ⊆ rows n x y := by
    intro z hz
    obtain ⟨⟨t,i⟩, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨ht,hi⟩ := mem_product.mp hi
    exact hb t ht i (mem_range.mp hi)
  have h := card_le_card hs
  rwa [card_image_of_injective _ hinj, card_product, card_range] at h

theorem norm_le_rows (n : ℕ) (x y : ℕ → ℤ) :
    normSize n / 2 ≤ ((rows n x y).card : ℝ) := by
  have h₁ : (n : ℝ) ≤ ((levels n y).card : ℝ) ^ 2 := by exact_mod_cast level_count n y
  have h₂ : Real.sqrt n ≤ ((levels n y).card : ℝ) :=
    (Real.sqrt_le_iff.mpr ⟨by positivity,h₁⟩)
  have h₃ : (n : ℝ) ≤ 2 * ((↑(n/2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show n ≤ 2 * (n/2 + 1) by omega)
  calc
    normSize n / 2 = Real.sqrt n * ((n : ℝ)/2) := by unfold normSize; ring
    _ ≤ ((levels n y).card : ℝ) * ((↑(n/2 : ℕ) : ℝ) + 1) :=
      mul_le_mul h₂ (by linarith) (by positivity) (by positivity)
    _ ≤ ((rows n x y).card : ℝ) := by exact_mod_cast level_rows n x y

theorem norm_le_h (n : ℕ) : normSize n ≤ (h n : ℝ) := by
  obtain ⟨x,y,he⟩ := h_attained n
  rw [← he, bill, Nat.cast_add]
  linarith [norm_le_rows n x y, norm_le_rows n y x]

theorem positive_h (n : ℕ) (hn : 0 < n) : (1:ℝ)/2 ≤ (h n : ℝ) / normSize n := by
  have hpos : 0 < normSize n := by unfold normSize; positivity
  exact (le_div_iff₀ hpos).mpr (by linarith [norm_le_h n])

end Stick

namespace Stick

/-- If the low digit carries, add one to the high digit before finding its difference. -/
theorem IsCover.step {v : ℕ} {E : Finset ℕ} (h : IsCover v E) (hv : 0 < v)
    (s : ℕ) (hs : s ≤ v) :
    ∃ d ∈ E, ∃ e ∈ E, d + s = e ∨ d + s = e + v := by
  rcases hs.eq_or_lt with rfl | hlt
  · obtain ⟨d, hd, e, he, _⟩ := h.2 0 hv
    exact ⟨d, hd, d, hd, Or.inr rfl⟩
  · exact h.2 s hlt

theorem combine {u v : ℕ} {D E : Finset ℕ} (hu : 0 < u) (hv : 0 < v)
    (hd : IsCover u D) (he : IsCover v E) :
    ∃ F : Finset ℕ, IsCover (u * v) F ∧ F.card ≤ D.card * E.card := by
  let F := (D ×ˢ E).image (fun z => z.1 + u * z.2)
  have mem (a : ℕ) (ha : a ∈ D) (b : ℕ) (hb : b ∈ E) : a + u * b ∈ F := by
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    change a + u * b < _
    have ha' := hd.1 a ha
    have hb' : b + 1 ≤ v := he.1 b hb
    have := Nat.mul_le_mul_left u hb'
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · intro r hr
    have hq : r / u < v := (Nat.div_lt_iff_lt_mul hu).mpr (by simpa [Nat.mul_comm] using hr)
    have rr := Nat.mod_add_div r u
    obtain ⟨a, ha, b, hb, h | h⟩ := hd.2 _ (Nat.mod_lt r hu)
    · obtain ⟨c, hc, d, hda, g | g⟩ := he.2 _ hq
      · refine ⟨_, mem _ ha _ hc, _, mem _ hb _ hda, Or.inl ?_⟩
        rw [←h, ←g, Nat.mul_add]
        omega
      · refine ⟨_, mem _ ha _ hc, _, mem _ hb _ hda, Or.inr ?_⟩
        rw [←h]
        have := congrArg (u * ·) g
        simp only [Nat.mul_add] at this
        omega
    · obtain ⟨c, hc, d, hda, g | g⟩ := he.step hv (r / u + 1) hq
      · refine ⟨_, mem _ ha _ hc, _, mem _ hb _ hda, Or.inl ?_⟩
        have := congrArg (u * ·) g
        simp only [Nat.mul_add, Nat.mul_one] at this
        omega
      · refine ⟨_, mem _ ha _ hc, _, mem _ hb _ hda, Or.inr ?_⟩
        have := congrArg (u * ·) g
        simp only [Nat.mul_add, Nat.mul_one] at this
        omega
  · rw [← Finset.card_product]
    exact Finset.card_image_le

end Stick

/-!
Singer's projective-plane construction. Powers of a generator of the multiplicative
group of the cubic extension index the points. A two-dimensional subspace meets
every multiplicative translate in a nonzero vector.
-/

namespace Stick

open Subgroup Submonoid

private theorem singer_arith (q : ℕ) (hq : 1 < q) :
    (q ^ 2 + q + 1) * (q - 1) = q ^ 3 - 1 ∧
    (q + 1) * (q - 1) = q ^ 2 - 1 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
  rw [Nat.add_sub_cancel_left]
  constructor
  · have h : (1 + b) ^ 3 = ((1 + b) ^ 2 + (1 + b) + 1) * b + 1 := by ring
    omega
  · have h : (1 + b) ^ 2 = (1 + b + 1) * b + 1 := by ring
    omega

private theorem singer_plane (K L : Type*) [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Module.Finite K L] (hd : Module.finrank K L = 3) :
    ∃ V : Submodule K L, Nat.card V = Nat.card K ^ 2 := by
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := K) (M := L)
    (show 2 ≤ Module.finrank K L by omega)
  refine ⟨Submodule.span K (Set.range b), ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := K), finrank_span_eq_card hb, Fintype.card_fin]

private theorem singer_meet {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (V : Submodule K L) (h : Nat.card L < Nat.card V ^ 2) (a : L) :
    ∃ t : L, t ≠ 0 ∧ t ∈ V ∧ a * t ∈ V := by
  classical
  let := Fintype.ofFinite L
  let := Fintype.ofFinite V
  have hc : Fintype.card L < Fintype.card (V × V) := by
    rw [Fintype.card_prod, ← sq, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact h
  obtain ⟨⟨x,y⟩, ⟨x',y'⟩, hne, he⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun p : V × V => (p.1 : L) - a * (p.2 : L)) hc
  change (x : L) - a * (y : L) = (x' : L) - a * (y' : L) at he
  have hy : (y : L) ≠ (y' : L) := by
    intro heq
    rw [heq] at he
    exact hne (Prod.ext (Subtype.ext (sub_left_inj.mp he)) (Subtype.ext heq))
  refine ⟨(y : L) - (y' : L), sub_ne_zero.mpr hy, V.sub_mem y.property y'.property, ?_⟩
  have hxy : a * ((y : L) - (y' : L)) = (x : L) - (x' : L) := by
    rw [mul_sub]
    linear_combination -he
  rw [hxy]
  exact V.sub_mem x.property x'.property

private theorem singer_card {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (V : Submodule K L) (g : Lˣ) (D : Finset ℕ) (m q : ℕ)
    (hm : 0 < m) (hq : 1 < q) (hc : Nat.card V = q ^ 2)
    (ho : orderOf g = m * (q - 1))
    (hd : ∀ d ∈ D, d < m)
    (hv : ∀ d ∈ D, ∀ j : ℕ, (g : L) ^ (m * j + d) ∈ V) :
    D.card ≤ q + 1 := by
  classical
  let := Fintype.ofFinite V
  let I (z : ↥D × Fin (q - 1)) := m * z.2.val + z.1.val
  have hI (z : ↥D × Fin (q - 1)) : I z < orderOf g := by
    rw [ho]
    calc
      I z < m * (z.2.val + 1) := by
        rw [mul_add, mul_one]
        exact Nat.add_lt_add_left (hd z.1.val z.1.property) _
      _ ≤ m * (q - 1) := Nat.mul_le_mul_left m z.2.isLt
  let f (z : ↥D × Fin (q - 1)) : V :=
    ⟨(g : L) ^ I z, hv z.1.val z.1.property z.2.val⟩
  have hf : Function.Injective f := by
    intro a b he
    have hp : g ^ I a = g ^ I b := by
      apply Units.ext
      exact congrArg (fun v : V => (v : L)) he
    have heq : I a = I b := pow_injOn_Iio_orderOf (hI a) (hI b) hp
    have h₁ : a.1.val = b.1.val := by
      have hmod := congrArg (· % m) heq
      dsimp only [I] at hmod
      rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (hd _ a.1.property),
        Nat.mod_eq_of_lt (hd _ b.1.property)] at hmod
    refine Prod.ext (Subtype.ext h₁) (Fin.ext ?_)
    apply Nat.mul_left_cancel hm
    dsimp only [I] at heq
    rw [h₁] at heq
    exact Nat.add_right_cancel heq
  have h0 : (0 : V) ∉ Set.range f := by
    rintro ⟨z, hz⟩
    have hzero : (g : L) ^ I z = 0 := congrArg (fun v : V => (v : L)) hz
    exact pow_ne_zero _ g.ne_zero hzero
  have hlt := Fintype.card_lt_of_injective_of_notMem f hf h0
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_eq_nat_card, hc] at hlt
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hq)
  rw [(singer_arith q hq).2]
  omega

private theorem singer_cover {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] (V : Submodule K L) (g : Lˣ) (D : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hg : ∀ x : Lˣ, x ∈ zpowers g)
    (hcard : Nat.card L < Nat.card V ^ 2)
    (hd : ∀ d ∈ D, d < m)
    (hmod : ∀ j : ℕ, (g : L) ^ j ∈ V → j % m ∈ D) :
    IsCover m D := by
  refine ⟨hd, ?_⟩
  intro r hr
  obtain ⟨t, ht, hV, hW⟩ := singer_meet V hcard ((g : L) ^ r)
  obtain ⟨i, hi⟩ : Units.mk0 t ht ∈ powers g := by
    rw [mem_powers_iff_mem_zpowers]
    exact hg _
  have ht' : (g : L) ^ i = t := by
    exact congrArg Units.val hi
  have h₁ := hmod i (by rw [ht']; exact hV)
  have h₂ := hmod (i + r) (by rw [Nat.add_comm, pow_add, ht']; exact hW)
  refine ⟨_, h₁, _, h₂, ?_⟩
  rw [← Nat.mod_add_mod i m r]
  by_cases h : i % m + r < m
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · right
    have hi' := Nat.mod_lt i hm
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ i % m + r),
      Nat.mod_eq_of_lt (by omega : i % m + r - m < m)]
    omega

private theorem singer_field (K L : Type*) [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Module.Finite K L] (hd : Module.finrank K L = 3) :
    ∃ D : Finset ℕ, IsCover (Nat.card K ^ 2 + Nat.card K + 1) D ∧
      D.card ≤ Nat.card K + 1 := by
  classical
  let q := Nat.card K
  let m := q ^ 2 + q + 1
  have hq : 1 < q := Finite.one_lt_card
  have hm : 0 < m := Nat.succ_pos _
  have hL : Nat.card L = q ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := K), hd]
  obtain ⟨V, hV⟩ := singer_plane K L hd
  change Nat.card V = q ^ 2 at hV
  have hcard : Nat.card L < Nat.card V ^ 2 := by
    rw [hL, hV, ← pow_mul]
    exact Nat.pow_lt_pow_right hq (by decide)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have ho : orderOf g = m * (q - 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hL]
    exact (singer_arith q hq).1.symm
  have he : algebraMap K L (Algebra.norm K (g : L)) = (g : L) ^ m := by
    rw [FiniteField.algebraMap_norm_eq_pow, hL, ← (singer_arith q hq).1,
      Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hq)]
  have hn : Algebra.norm K (g : L) ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact pow_ne_zero m g.ne_zero he.symm
  have periodic (j i : ℕ) : (g : L) ^ (m * j + i) ∈ V ↔ (g : L) ^ i ∈ V := by
    rw [pow_add, pow_mul, ← he, ← map_pow, ← Algebra.smul_def]
    exact V.smul_mem_iff (pow_ne_zero _ hn)
  let D := (Finset.range m).filter fun i => (g : L) ^ i ∈ V
  have hd' (i : ℕ) : i ∈ D ↔ i < m ∧ (g : L) ^ i ∈ V := by
    simp only [D, Finset.mem_filter, Finset.mem_range]
  have hd₁ : ∀ i ∈ D, i < m := fun i hi => ((hd' i).mp hi).1
  have hmod (i : ℕ) (hi : (g : L) ^ i ∈ V) : i % m ∈ D := by
    refine (hd' _).mpr ⟨Nat.mod_lt _ hm, (periodic (i / m) (i % m)).mp ?_⟩
    rwa [Nat.div_add_mod]
  refine ⟨D, singer_cover V g D m hm hg hcard hd₁ hmod, ?_⟩
  exact singer_card V g D m q hm hq hV ho hd₁
    (fun i hi j => (periodic j i).mpr ((hd' i).mp hi).2)

/-- Singer's cyclic difference basis for any prime power. -/
theorem singer (p a : ℕ) (hp : Nat.Prime p) (ha : 0 < a) :
    ∃ D : Finset ℕ, IsCover (scale p a) D ∧ D.card ≤ p ^ a + 1 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have h := singer_field (GaloisField p a) (FiniteField.Extension (GaloisField p a) p 3)
    (FiniteField.finrank_extension (GaloisField p a) p 3)
  rw [GaloisField.card p a ha.ne'] at h
  exact h

end Stick

/-!
Two close powers interpolate all sufficiently large scales.
This argument uses compactness and the Archimedean property instead of prime gaps.
-/

namespace Stick

open Filter

private theorem close_powers (r : ℝ) (hr : 1 < r) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (2 : ℝ) ^ a ≠ 3 ^ b ∧ 2 ^ a < r * 3 ^ b ∧ 3 ^ b < r * 2 ^ a := by
  have hpow : ∀ n : ℕ, ∃ v : ℕ, (2 : ℝ) ^ v ≤ 3 ^ n ∧ (3 : ℝ) ^ n < 2 ^ (v + 1) :=
    fun n => exists_nat_pow_near (x := (3 : ℝ)^n) (y := 2)
      (one_le_pow₀ (by norm_num)) (by norm_num)
  choose v hlo hhi using hpow
  let f : ℕ → ℝ := fun i => 3 ^ i / 2 ^ v i
  have hf (n : ℕ) : f n ∈ Set.Icc (1 : ℝ) 2 := by
    refine ⟨(one_le_div (by positivity)).2 (hlo n), (div_le_iff₀ (by positivity)).2 ?_⟩
    simpa only [pow_succ'] using (hhi n).le
  obtain ⟨z, _, g, hg, hlim⟩ := isCompact_Icc.tendsto_subseq hf
  obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (r - 1) (by linarith)
  let i := g m
  let j := g (m+1)
  have hij : i < j := hg (Nat.lt_succ_self m)
  have hdist : |f i - f j| < r - 1 := by
    rw [← Real.dist_eq]
    exact hm m le_rfl (m+1) (Nat.le_succ m)
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hdist
  have hfi : f i < r * f j := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr (hf j).1)]
  have hfj : f j < r * f i := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr (hf i).1)]
  have hstep : (2 : ℝ) ^ (v i + 1) ≤ 3 ^ j := by
    calc
      _ = 2 ^ v i * 2 := pow_succ _ _
      _ ≤ 3 ^ i * 3 := mul_le_mul (hlo i) (by norm_num) (by norm_num) (by positivity)
      _ = 3 ^ (i + 1) := (pow_succ _ _).symm
      _ ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hij
  have hv : v i < v j := by
    by_contra! hl
    exact (hhi j).not_ge ((pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hl)).trans hstep)
  let a := v j - v i
  let b := j - i
  have ha : 0 < a := Nat.sub_pos_of_lt hv
  have hb : 0 < b := Nat.sub_pos_of_lt hij
  have hmul : f i * 3 ^ b = f j * 2 ^ a := by
    apply mul_right_cancel₀ (show (2 : ℝ) ^ v i ≠ 0 by positivity)
    calc
      _ = (3 : ℝ) ^ i * 3 ^ b := by dsimp [f]; field_simp
      _ = 3 ^ j := by rw [← pow_add, Nat.add_sub_of_le hij.le]
      _ = f j * 2 ^ a * 2 ^ v i := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hv.le]
        exact (div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ v j ≠ 0)).symm
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · intro heq
    have hnat : (2 : ℕ) ^ a = 3 ^ b := by exact_mod_cast heq
    have hdiv : (2 : ℕ) ∣ 3 ^ b := hnat ▸ dvd_pow_self 2 ha.ne'
    exact (by decide : ¬ (2 : ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hdiv)
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ f j from le_trans zero_le_one (hf j).1)
    rw [← hmul, ← mul_assoc, mul_comm (f j)]
    exact mul_lt_mul_of_pos_right hfi (by positivity)
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ f i from le_trans zero_le_one (hf i).1)
    rw [hmul, ← mul_assoc, mul_comm (f i)]
    exact mul_lt_mul_of_pos_right hfj (by positivity)

private theorem cover_powers (p q r : ℝ) (hq : 1 < q) (hp : q < p) (hr : p < r*q) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, B ≤ x → ∃ a b : ℕ,
      x ≤ p ^ a * q ^ b ∧ p ^ a * q ^ b ≤ r * x := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hratio : 1 < p / q := (one_lt_div hq0).2 hp
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt q hratio
  refine ⟨q ^ R, by positivity, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := (one_le_pow₀ hq.le).trans hx
  obtain ⟨m, hm, hn⟩ := exists_nat_pow_near hx1 hq
  have hRm : R ≤ m := by
    by_contra! h
    exact hn.not_ge ((pow_le_pow_right₀ hq.le h).trans hx)
  have hy : 1 ≤ x / q ^ m := (one_le_div (by positivity)).2 hm
  have hyq : x / q ^ m < q := (div_lt_iff₀ (by positivity)).2 (by
    rw [← pow_succ']; exact hn)
  obtain ⟨l, hl, hu⟩ := exists_nat_pow_near hy hratio
  have hle : l < R := by
    by_contra! h
    exact (hyq.trans hR).not_ge ((pow_le_pow_right₀ hratio.le h).trans hl)
  let a := l + 1
  have ham : a ≤ m := le_trans hle hRm
  have eq : (p / q) ^ a * q ^ m = p ^ a * q ^ (m - a) := by
    rw [div_pow, show q ^ m = q ^ a * q ^ (m - a) by rw [← pow_add, Nat.add_sub_of_le ham]]
    field_simp
  refine ⟨a, m-a, ?_, ?_⟩
  · rw [← eq]
    exact ((div_lt_iff₀ (by positivity)).mp hu).le
  · rw [← eq]
    calc
      _ = p / q * ((p / q) ^ l * q ^ m) := by rw [← mul_assoc, ← pow_succ']
      _ ≤ r * x := mul_le_mul ((div_lt_iff₀ hq0).2 hr).le
          ((le_div_iff₀ (by positivity)).mp hl) (by positivity)
          (show 0 ≤ r from le_trans (by positivity : 0 ≤ p / q) ((div_lt_iff₀ hq0).2 hr).le)

private theorem two_three_net (r : ℝ) (hr : 1 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, B ≤ x → ∃ i j : ℕ,
      x ≤ 2 ^ i * 3 ^ j ∧ 2 ^ i * 3 ^ j ≤ r * x := by
  obtain ⟨a, b, ha, hb, hne, h₁, h₂⟩ := close_powers r hr
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨B, hB, hc⟩ := cover_powers _ _ r (one_lt_pow₀ (by norm_num) ha.ne') hl h₂
    refine ⟨B, hB, ?_⟩
    intro x hx
    obtain ⟨i, j, h⟩ := hc x hx
    refine ⟨a*j, b*i, ?_⟩
    rw [pow_mul, pow_mul, mul_comm (((2 : ℝ) ^ a) ^ j)]
    exact h
  · obtain ⟨B, hB, hc⟩ := cover_powers _ _ r (one_lt_pow₀ (by norm_num) hb.ne') hl h₁
    refine ⟨B, hB, ?_⟩
    intro x hx
    obtain ⟨i, j, h⟩ := hc x hx
    refine ⟨a*i, b*j, ?_⟩
    rw [pow_mul, pow_mul]
    exact h

/-- Arbitrarily large powers of two and three give a multiplicative net. -/
theorem large_power_net (r T : ℝ) (hr : 1 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, B ≤ x → ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
      T ≤ (2 : ℝ)^i ∧ T ≤ (3 : ℝ)^j ∧
      x ≤ 2 ^ i * 3 ^ j ∧ 2 ^ i * 3 ^ j ≤ r * x := by
  obtain ⟨B, hB, hc⟩ := two_three_net r hr
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt T (show (1 : ℝ) < 2 by norm_num)
  let a := t + 1
  let C := (2 : ℝ) ^ a * 3 ^ a
  have hC : 0 < C := by unfold C; positivity
  refine ⟨B*C, by positivity, ?_⟩
  intro x hx
  obtain ⟨i, j, hlo, hhi⟩ := hc (x/C) ((le_div_iff₀ hC).mpr hx)
  refine ⟨i+a, j+a, by unfold a; omega, by unfold a; omega, ?_, ?_, ?_, ?_⟩
  · exact ht.le.trans (pow_le_pow_right₀ (by norm_num) (by unfold a; omega))
  · exact ht.le.trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) t).trans
      (pow_le_pow_right₀ (by norm_num) (by unfold a; omega)))
  · rw [pow_add (2 : ℝ) i a, pow_add (3 : ℝ) j a, mul_mul_mul_comm]
    exact (div_le_iff₀ hC).mp hlo
  · rw [pow_add (2 : ℝ) i a, pow_add (3 : ℝ) j a, mul_mul_mul_comm]
    have h := mul_le_mul_of_nonneg_right hhi hC.le
    rwa [mul_assoc r, div_mul_cancel₀ _ hC.ne'] at h

end Stick

/-! Normalized cost of the two cyclic difference covers. -/

namespace Stick

open Filter

private theorem scale_error (p q r x : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 1 < r) (hx : 0 ≤ x)
    (hp' : 1 / (r - 1) ≤ p) (hq' : 1 / (r - 1) ≤ q)
    (hlo : x ≤ p*q) (hhi : p*q ≤ r*x) :
    x ^ 2 ≤ (p ^ 2 + p + 1) * (q ^ 2 + q + 1) ∧
    (p ^ 2 + p + 1) * (q ^ 2 + q + 1) * ((p+1)*(q+1)) ≤ r ^ 9 * x ^ 3 := by
  have hr0 : 0 < r := by linarith
  have hpr : p+1 ≤ r*p := by
    linarith [(div_le_iff₀ (sub_pos.mpr hr)).mp hp']
  have hqr : q+1 ≤ r*q := by
    linarith [(div_le_iff₀ (sub_pos.mpr hr)).mp hq']
  constructor
  · calc
      _ ≤ (p*q) ^ 2 := pow_le_pow_left₀ hx hlo 2
      _ = p ^ 2 * q ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · calc
      _ ≤ (p+1) ^ 2 * (q+1) ^ 2 * ((p+1)*(q+1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)) (by positivity)
      _ = ((p+1)*(q+1)) ^ 3 := by ring
      _ ≤ (r*p*(r*q)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul hpr hqr (by positivity) (by positivity)) 3
      _ = r ^ 6 * (p*q) ^ 3 := by ring
      _ ≤ r ^ 6 * (r*x) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhi 3) (by positivity)
      _ = r ^ 9 * x ^ 3 := by ring

private theorem normSize_ratio (n k : ℕ) (hn : 0 < n) :
    Real.sqrt ((k : ℝ) / n) ^ 3 * normSize n = normSize k := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos hn'
  unfold normSize
  rw [pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_div (by positivity)]
  field_simp

/-- For each fixed old side count, fine grids can be chosen just large enough
to reach any sufficiently large new side count with negligible normalized loss. -/
theorem dense_scales (n : ℕ) (hn : 0 < n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
      k ≤ n * (scale 2 i * scale 3 j) ∧
      ((scale 2 i * scale 3 j : ℕ) : ℝ) * (((2 ^ i + 1) * (3 ^ j + 1) : ℕ) : ℝ) *
        normSize n ≤ (1 + ε) * normSize k := by
  obtain ⟨r, hr0, hrl, hru⟩ := exists_pow_btwn (show (9 : ℕ) ≠ 0 by decide)
    (show (1 : ℝ) < 1 + ε by linarith) (by positivity)
  have hr : 1 < r := by
    by_contra! h
    exact hrl.not_ge (pow_le_one₀ hr0.le h)
  obtain ⟨B, _, hcov⟩ := large_power_net r (1 / (r - 1)) hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) / n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hn')
  filter_upwards [ht.eventually (eventually_ge_atTop B)] with k hk
  obtain ⟨i, j, hi, hj, hp, hq, hlo, hhi⟩ := hcov _ hk
  obtain ⟨hm, hc⟩ := scale_error ((2 : ℝ)^i) ((3 : ℝ)^j) r (Real.sqrt ((k : ℝ) / n))
    (by positivity) (by positivity) hr (Real.sqrt_nonneg _) hp hq hlo hhi
  have hM : ((scale 2 i * scale 3 j : ℕ) : ℝ) =
      (((2 : ℝ)^i)^2 + 2^i + 1) * (((3 : ℝ)^j)^2 + 3^j + 1) := by
    unfold scale
    norm_num
  have hD : (((2^i + 1) * (3^j + 1) : ℕ) : ℝ) =
      ((2 : ℝ)^i + 1) * ((3 : ℝ)^j + 1) := by norm_num
  refine ⟨i, j, hi, hj, ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity), ← hM] at hm
    have h := (div_le_iff₀ hn').mp hm
    rw [mul_comm] at h
    exact_mod_cast h
  · rw [hM, hD]
    calc
      _ ≤ r ^ 9 * Real.sqrt ((k : ℝ) / n) ^ 3 * normSize n :=
        mul_le_mul_of_nonneg_right hc (by unfold normSize; positivity)
      _ = r ^ 9 * normSize k := by rw [mul_assoc, normSize_ratio n k hn]
      _ ≤ _ := mul_le_mul_of_nonneg_right hru.le (by unfold normSize; positivity)

end Stick

namespace Stick

/-- The coarse horizontal point, its position within a cell and its row offset. -/
def thick (m : ℕ) (D : Finset ℕ) (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (A ×ˢ (Finset.range m ×ˢ D)).image fun t =>
    ((m : ℤ) * t.1.1 + t.2.1, (m : ℤ) * t.1.2 + t.2.2)

theorem thick_card (m : ℕ) (D : Finset ℕ) (A : Finset (ℤ × ℤ)) :
    (thick m D A).card ≤ m * D.card * A.card := by
  unfold thick
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_product, Finset.card_range]
  exact le_of_eq (Nat.mul_comm _ _)

/-- For a fine side choose a coarse side, possibly zero, and compatible offsets. -/
theorem project_side {m : ℕ} {D : Finset ℕ} (hm : 0 < m) (hD : IsCover m D)
    (n s : ℕ) (h : s ≤ n * m) :
    ∃ k d e : ℕ, k ≤ n ∧ d ∈ D ∧ e ∈ D ∧ d + s = m * k + e := by
  obtain ⟨d, hd, e, he, hd'⟩ := hD.2 _ (Nat.mod_lt s hm)
  have hs := Nat.mod_add_div s m
  have hh := Nat.mul_comm n m
  rcases hd' with hl | hr
  · refine ⟨s / m, d, e, ?_, hd, he, by omega⟩
    exact Nat.le_of_mul_le_mul_left (by omega) hm
  · refine ⟨s / m + 1, d, e, ?_, hd, he, ?_⟩
    · have dd := hD.1 d hd
      change s / m < n
      exact Nat.lt_of_mul_lt_mul_left (by omega : m * (s / m) < m * n)
    · rw [Nat.mul_add, Nat.mul_one]
      omega

theorem mem_rails {k : ℕ} {x y a b : ℤ} :
    (a,b) ∈ rails k x y ↔ ∃ i : ℕ, i ≤ k ∧ a = x + i ∧ (b = y ∨ b = y + k) := by
  simp only [rails, Finset.mem_union, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
    Prod.mk.injEq]
  constructor
  · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · exact ⟨i, hi, rfl, .inl rfl⟩
    · exact ⟨i, hi, rfl, .inr rfl⟩
  · rintro ⟨i, hi, rfl, rfl | rfl⟩
    · exact .inl ⟨i, hi, rfl, rfl⟩
    · exact .inr ⟨i, hi, rfl, rfl⟩

/-- Along a side, every projected point lies between its two projected ends. -/
theorem project_rails {m s k d e : ℕ} {D : Finset ℕ}
    (hm : 0 < m) (hD : IsCover m D) (hd : d ∈ D) (he : e ∈ D)
    (hs : d + s = m * k + e) (x y : ℤ) :
    rails s ((m : ℤ) * x + d) ((m : ℤ) * y + d)
      ⊆ thick m D (rails (max 1 k) x y) := by
  rintro ⟨a,b⟩ hab
  obtain ⟨i, hi, ha, hb⟩ := mem_rails.mp hab
  have hk : (d + i) / m ≤ k := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [Nat.succ_mul, Nat.mul_comm k m]
    have := hD.1 e he
    omega
  have ha' : (m : ℤ) * (x + ((d + i) / m : ℕ)) + ((d + i) % m : ℕ) = a := by
    have hg := Nat.mod_add_div (d + i) m
    have hgi : (↑((d+i) % m) : ℤ) + (m : ℤ) * ((d+i) / m : ℕ) = (d : ℤ) + i := by
      exact_mod_cast hg
    rw [ha, mul_add]
    omega
  have hb' : ∃ y' : ℤ, ∃ d' ∈ D, (y' = y ∨ y' = y + (max 1 k : ℕ)) ∧
      (m : ℤ) * y' + d' = b := by
    rcases hb with hz | hz
    · exact ⟨y, d, hd, Or.inl rfl, hz.symm⟩
    · refine ⟨y + k, e, he, ?_, ?_⟩
      · by_cases hk0 : k = 0
        · exact Or.inl (by simp [hk0])
        · exact Or.inr (by rw [max_eq_right (show 1 ≤ k by omega)])
      · have hs' : (d : ℤ) + s = (m : ℤ) * k + e := by exact_mod_cast hs
        rw [hz, mul_add]
        omega
  obtain ⟨y', d', hd', hy', hh⟩ := hb'
  exact Finset.mem_image.mpr
    ⟨((x + ((d + i) / m : ℕ),y'),( (d+i) % m,d')),
      Finset.mem_product.mpr ⟨mem_rails.mpr ⟨_, hk.trans (le_max_right _ _), rfl, hy'⟩,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm), hd'⟩⟩,
      Prod.ext ha' hh⟩


/-- In this bound k=0 is allowed in the decomposition. Its entire fine square
can use the fine blocks over the starting corner of the original square of side 1. -/
theorem lift_bill {m : ℕ} {D : Finset ℕ} (hm : 0 < m) (hD : IsCover m D)
    (n : ℕ) (hn : 0 < n) (x y : ℕ → ℤ) :
    ∃ X Y : ℕ → ℤ, bill (n * m) X Y ≤ m * D.card * bill n x y := by
  have aux (s : ℕ) :
      ∃ k d e : ℕ, s ≤ n * m → k ≤ n ∧ d ∈ D ∧ e ∈ D ∧ d + s = m * k + e := by
    by_cases h : s ≤ n * m
    · obtain ⟨k,d,e,hk⟩ := project_side hm hD n s h
      exact ⟨k,d,e,fun _ => hk⟩
    · exact ⟨0,0,0,fun hs => (h hs).elim⟩
  choose k d e spec using aux
  let lift (f : ℕ → ℤ) (s : ℕ) := (m : ℤ) * f (max 1 (k s)) + (d s : ℤ)
  have key (f g : ℕ → ℤ) :
      rows (n * m) (lift f) (lift g) ⊆ thick m D (rows n f g) := by
    intro z hz
    obtain ⟨s, hs, hrails⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hk, hd, he, heq⟩ := spec s (Finset.mem_Icc.mp hs).2
    have hrails' := project_rails hm hD hd he heq (f (max 1 (k s))) (g (max 1 (k s))) hrails
    obtain ⟨⟨p, t⟩, hpt, rfl⟩ := Finset.mem_image.mp hrails'
    obtain ⟨hp, ht⟩ := Finset.mem_product.mp hpt
    have ih : p ∈ rows n f g :=
      Finset.mem_biUnion.mpr ⟨max 1 (k s), Finset.mem_Icc.mpr
        ⟨le_max_left _ _, max_le hn hk⟩, hp⟩
    exact Finset.mem_image.mpr ⟨(p,t), Finset.mem_product.mpr ⟨ih,ht⟩, rfl⟩
  refine ⟨lift x, lift y, ?_⟩
  unfold bill
  rw [Nat.mul_add]
  exact Nat.add_le_add
    ((Finset.card_le_card (key x y)).trans (thick_card _ _ _))
    ((Finset.card_le_card (key y x)).trans (thick_card _ _ _))

end Stick

namespace Stick

open Filter Topology

theorem scale_pos (p i : ℕ) : 0 < scale p i := by
  unfold scale
  omega

theorem h_lift {m : ℕ} {D : Finset ℕ} (hm : 0 < m) (hD : IsCover m D)
    (n : ℕ) (hn : 0 < n) :
    h (n * m) ≤ m * D.card * h n := by
  obtain ⟨x,y,hxy⟩ := h_attained n
  obtain ⟨X,Y,hXY⟩ := lift_bill hm hD n hn x y
  rw [hxy] at hXY
  exact (h_bound _ _ _).trans hXY

/-- Expand a fixed optimal point layout at an arbitrary pair of Singer scales. -/
theorem h_scaled (n : ℕ) (hn : 0 < n) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    h (n * (scale 2 i * scale 3 j)) ≤ (scale 2 i * scale 3 j) *
      ((2 ^ i + 1) * (3 ^ j + 1)) * h n := by
  obtain ⟨D, hd, hcd⟩ := singer 2 i (by decide) hi
  obtain ⟨E, he, hce⟩ := singer 3 j (by decide) hj
  obtain ⟨F, hf, hcf⟩ := combine (scale_pos _ _) (scale_pos _ _) hd he
  have hx := h_lift (Nat.mul_pos (scale_pos _ _) (scale_pos _ _)) hf n hn
  exact hx.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (hcf.trans (Nat.mul_le_mul hcd hce))))

theorem normSize_pos {n : ℕ} (hn : 0 < n) : 0 < normSize n := by
  unfold normSize
  positivity

/-- A fixed finite pattern yields an asymptotic upper bound at every sufficiently large size. -/
theorem eventually_scaled (n : ℕ) (hn : 0 < n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (h k : ℝ) / normSize k ≤ (1+ε) * ((h n : ℝ) / normSize n) := by
  filter_upwards [dense_scales n hn ε he, eventually_ge_atTop (1 : ℕ)] with k hk hkpos
  obtain ⟨i,j,hi,hj,hkn,hscale⟩ := hk
  have hle := (h_mono hkn).trans (h_scaled n hn i j hi hj)
  have hle' :
      (h k : ℝ) ≤ (((scale 2 i * scale 3 j : ℕ) : ℝ) *
        (((2 ^ i + 1) * (3 ^ j + 1) : ℕ) : ℝ)) * (h n : ℝ) := by
    exact_mod_cast hle
  have p := normSize_pos hn
  have q := normSize_pos (show 0 < k from hkpos)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ q p).mpr
  refine (mul_le_mul_of_nonneg_right hle' p.le).trans ?_
  rw [mul_right_comm _ (h n : ℝ), mul_right_comm (1+ε) (h n : ℝ)]
  exact mul_le_mul_of_nonneg_right hscale (by positivity)

/-- A variational formula in terms of finite, direction-counted grid point sets. -/
noncomputable def limitCost : ℝ :=
  sInf (Set.range (fun i : ℕ => (h (i+1) : ℝ) / normSize (i+1)))

theorem limit_le_bill (n : ℕ) (hn : 0 < n) : limitCost ≤ (h n : ℝ) / normSize n := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact div_nonneg (by positivity) (normSize_pos (by omega)).le
  · exact ⟨n-1, by simp [Nat.sub_add_cancel hn]⟩

theorem limit_le_layout (n : ℕ) (hn : 0 < n) (x y : ℕ → ℤ) :
    limitCost ≤ (bill n x y : ℝ) / normSize n :=
  (limit_le_bill n hn).trans (div_le_div_of_nonneg_right
    (by exact_mod_cast h_bound n x y) (normSize_pos hn).le)

/-- The normalization with horizontal and vertical grid points converges. -/
theorem h_tendsto : Tendsto (fun k : ℕ => (h k : ℝ) / normSize k) atTop (𝓝 limitCost) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact hb.trans_le (limit_le_bill k hk)
  · intro b hb
    obtain ⟨_, ⟨i,rfl⟩, hi⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty (fun i : ℕ => (h (i+1) : ℝ) / normSize (i+1))) hb
    let z : ℝ := (h (i+1) : ℝ) / normSize (i+1)
    have hz : 0 ≤ z := div_nonneg (by positivity) (normSize_pos (by omega)).le
    change z < b at hi
    let ε := (b - z) / (z + 1)
    have he : 0 < ε := div_pos (sub_pos.mpr hi) (by positivity)
    have eid : ε * (z+1) = b-z := div_mul_cancel₀ _ (by positivity)
    filter_upwards [eventually_scaled _ (Nat.succ_pos i) ε he] with k hk
    refine hk.trans_lt ?_
    change (1+ε)*z < b
    linarith

theorem normalized_error :
    Tendsto (fun k : ℕ => (4 : ℝ) / Real.sqrt k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Convergence and an exact infimum formula for the minimum number of matchsticks. -/
theorem matchsticks_tendsto :
    Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) * Real.sqrt n)) atTop (𝓝 limitCost) := by
  have lo := h_tendsto.sub normalized_error
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo h_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    change (h k : ℝ) / normSize k - 4 / Real.sqrt k ≤ (a k : ℝ) / normSize k
    have hk' : 0 < k := hk
    have hv : (h k : ℝ) ≤ a k + 4 * (k : ℝ) := by exact_mod_cast h_le_a k
    have ep : (0 : ℝ) < k := by exact_mod_cast hk'
    have es : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr ep
    rw [sub_le_iff_le_add]
    refine (div_le_div_of_nonneg_right hv (normSize_pos hk').le).trans (le_of_eq ?_)
    unfold normSize
    field_simp
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact div_le_div_of_nonneg_right (by exact_mod_cast a_le_h k) (normSize_pos hk).le

end Stick

namespace Stick

open Filter Topology

/-- One number for every finite placement. It uses vertices, separately in the two directions. -/
def testCosts : Set ℝ := {z | ∃ n : ℕ, 0 < n ∧ ∃ x y : ℕ → ℤ,
    z = (bill n x y : ℝ) / normSize n}

/-- The limit is exactly the greatest lower bound of all finite test costs.
No edge-count minimum or prior limit occurs in the test. -/
theorem limit_formula : IsGLB testCosts limitCost := by
  constructor
  · rintro b ⟨n, hn, x, y, rfl⟩
    exact limit_le_layout n hn x y
  · intro b hb
    apply le_csInf (Set.range_nonempty _)
    rintro z ⟨i,rfl⟩
    obtain ⟨x,y,hxy⟩ := h_attained (i+1)
    exact hb ⟨i+1, Nat.succ_pos i, x, y, by rw [hxy]⟩

theorem one_le_limit : 1 ≤ limitCost := by
  apply le_csInf (Set.range_nonempty _)
  rintro z ⟨i,rfl⟩
  exact (le_div_iff₀ (normSize_pos (Nat.succ_pos i))).mpr
    (by rw [one_mul]; exact norm_le_h _)

theorem matchsticks_rpow :
    Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 limitCost) := by
  have ev (n : ℕ) : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
    have eq : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
    rw [eq, Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
  simp_rw [ev]
  exact matchsticks_tendsto

/-- The original normalization, with an exact variational value independent of a(n). -/
theorem main :
    ∃ c : ℝ, 1 ≤ c ∧ IsGLB testCosts c ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2))) atTop (𝓝 c) :=
  ⟨limitCost, one_le_limit, limit_formula, matchsticks_rpow⟩

end Stick

/-!
The infimum over placements at fixed n is an effectively finite minimum.
Compress each coordinate by counting the occupied unit intervals to its left.
The projection of each side is a run of consecutive occupied intervals, so
compression preserves the length of each side and cannot increase the bill.
-/

namespace Stick

open Finset

private noncomputable def occupied (n : ℕ) (x : ℕ → ℤ) : Finset ℤ :=
  (Icc 1 n).biUnion fun k => Ico (x k) (x k + k)

private noncomputable def rankCoord (n : ℕ) (x : ℕ → ℤ) (t : ℤ) : ℤ :=
  ((occupied n x).filter (fun z => z < t)).card

private noncomputable def compress (n : ℕ) (x : ℕ → ℤ) (k : ℕ) : ℤ :=
  rankCoord n x (x k)

private theorem compress_bounded (n : ℕ) (x : ℕ → ℤ) (k : ℕ) :
    0 ≤ compress n x k ∧ compress n x k ≤ (n:ℤ)*(n+1) := by
  have hc : (occupied n x).card ≤ n*(n+1) := by
    have h := card_biUnion_le_card_mul (Icc 1 n) (fun i => Ico (x i) (x i + i)) (n+1)
      (by
        intro i hi
        have h := (mem_Icc.mp hi).2
        rw [Int.card_Ico]
        omega)
    simpa only [occupied,Nat.card_Icc,Nat.add_sub_cancel] using h
  have hle : ((occupied n x).filter (fun z => z < x k)).card ≤ n*(n+1) :=
    (card_filter_le _ _).trans hc
  unfold compress rankCoord
  exact ⟨by positivity,by exact_mod_cast hle⟩

private theorem rank_run (n : ℕ) (x : ℕ → ℤ) (k : ℕ) (hk : k ∈ Icc 1 n)
    (i : ℕ) (hi : i ≤ k) :
    rankCoord n x (x k + i) = compress n x k + i := by
  have he : (occupied n x).filter (fun z => z < x k + i) =
      (occupied n x).filter (fun z => z < x k) ∪ Ico (x k) (x k + i) := by
    ext z
    simp only [mem_filter, mem_union, mem_Ico]
    constructor
    · rintro ⟨hz,hz'⟩
      by_cases h : z < x k
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨by omega,hz'⟩
    · rintro (⟨hz,hz'⟩ | ⟨lo,up⟩)
      · exact ⟨hz,by omega⟩
      · exact ⟨mem_biUnion.mpr ⟨k,hk,mem_Ico.mpr ⟨lo,by omega⟩⟩,up⟩
  have hd : Disjoint ((occupied n x).filter (fun z => z < x k)) (Ico (x k) (x k + i)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    exact (mem_filter.mp hz).2.not_ge (mem_Ico.mp hz').1
  unfold compress rankCoord
  rw [he, card_union_of_disjoint hd, Int.card_Ico]
  omega

private theorem compressed_rows (n : ℕ) (x y : ℕ → ℤ) :
    (rows n (compress n x) (compress n y)).card ≤ (rows n x y).card := by
  let f (z : ℤ × ℤ) := (rankCoord n x z.1,rankCoord n y z.2)
  have hs : rows n (compress n x) (compress n y) ⊆ (rows n x y).image f := by
    intro z hz
    obtain ⟨k,hk,hz⟩ := mem_biUnion.mp hz
    rcases mem_union.mp hz with h₁|h₂
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
      refine mem_image.mpr ⟨(x k + i,y k),mem_biUnion.mpr
        ⟨k,hk,mem_union.mpr (Or.inl (mem_image.mpr ⟨i,hi,rfl⟩))⟩,?_⟩
      exact Prod.ext (rank_run n x k hk i (Nat.le_of_lt_succ (mem_range.mp hi))) rfl
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h₂
      refine mem_image.mpr ⟨(x k + i,y k + k),mem_biUnion.mpr
        ⟨k,hk,mem_union.mpr (Or.inr (mem_image.mpr ⟨i,hi,rfl⟩))⟩,?_⟩
      exact Prod.ext (rank_run n x k hk i (Nat.le_of_lt_succ (mem_range.mp hi)))
        (rank_run n y k hk k le_rfl)
  exact (card_le_card hs).trans card_image_le

theorem h_box (n : ℕ) :
    ∃ x y : ℕ → ℤ, bill n x y = h n ∧
      (∀ k, 0 ≤ x k ∧ x k ≤ (n:ℤ)*(n+1) ∧ 0 ≤ y k ∧ y k ≤ (n:ℤ)*(n+1)) := by
  obtain ⟨x,y,hxy⟩ := h_attained n
  refine ⟨compress n x,compress n y,?_,fun k => ?_⟩
  · have hc : bill n (compress n x) (compress n y) ≤ bill n x y :=
      Nat.add_le_add (compressed_rows n x y) (compressed_rows n y x)
    exact le_antisymm (hc.trans_eq hxy) (h_bound _ _ _)
  · exact ⟨(compress_bounded n x k).1, (compress_bounded n x k).2, compress_bounded n y k⟩

end Stick

/-! A finite enumeration of point-count costs for use in the limit formula. -/

namespace Stick

open Finset

/-- Entries indexed by 0 through n, with a harmless unused entry at 0. -/
abbrev CoordinateTable (n : ℕ) := Fin (n+1) → Fin (n*(n+1)+1)

def tableCoord {n : ℕ} (x : CoordinateTable n) (k : ℕ) : ℤ :=
  if h : k < n+1 then (x ⟨k,h⟩).val else 0

def tableCosts (n : ℕ) : Finset ℕ :=
  (univ : Finset (CoordinateTable n × CoordinateTable n)).image
    fun u => bill n (tableCoord u.1) (tableCoord u.2)

theorem table_nonempty (n : ℕ) : (tableCosts n).Nonempty := by
  let z : CoordinateTable n := fun _ => ⟨0,by omega⟩
  exact ⟨_,mem_image.mpr ⟨(z,z),mem_univ _,rfl⟩⟩

/-- The same h(n) as a minimum over a computable finite list of costs. -/
def finiteCost (n : ℕ) : ℕ := (tableCosts n).min' (table_nonempty n)

private theorem table_match (n : ℕ) (x : ℕ → ℤ)
    (hb : ∀ k, 0 ≤ x k ∧ x k ≤ (n:ℤ)*(n+1)) :
    ∃ u : CoordinateTable n, ∀ i ∈ Icc 1 n, tableCoord u i = x i := by
  have hc : ∀ k, (x k).toNat < n*(n+1)+1 := by
    intro k
    have hx : x k ≤ ((n*(n+1) : ℕ) : ℤ) := by
      push_cast
      exact (hb k).2
    omega
  refine ⟨fun i => ⟨(x i.val).toNat,hc i.val⟩,fun i hi => ?_⟩
  rw [tableCoord, dif_pos (Nat.lt_succ_of_le (mem_Icc.mp hi).2)]
  exact Int.toNat_of_nonneg (hb i).1

theorem finiteCost_eq (n : ℕ) : finiteCost n = h n := by
  rw [finiteCost, min'_eq_iff]
  constructor
  · obtain ⟨x,y,hxy,hb⟩ := h_box n
    obtain ⟨u,hu⟩ := table_match n x (fun k => ⟨(hb k).1,(hb k).2.1⟩)
    obtain ⟨v,hv⟩ := table_match n y (fun k => (hb k).2.2)
    have hrows : rows n (tableCoord u) (tableCoord v) = rows n x y := by
      apply biUnion_congr rfl
      intro k hk
      rw [hu k hk,hv k hk]
    have hcols : rows n (tableCoord v) (tableCoord u) = rows n y x := by
      apply biUnion_congr rfl
      intro k hk
      rw [hu k hk,hv k hk]
    refine mem_image.mpr ⟨(u,v),mem_univ _,?_⟩
    change bill n (tableCoord u) (tableCoord v) = _
    rw [bill,hrows,hcols]
    exact hxy
  · intro c hc
    obtain ⟨u,_,rfl⟩ := mem_image.mp hc
    exact h_bound n _ _

end Stick

namespace Stick

open Filter Topology

/-- A countable infimum with a finite, explicitly enumerable minimization at each index. -/
theorem finite_formula : limitCost =
    sInf (Set.range (fun i : ℕ => (finiteCost (i+1) : ℝ) / normSize (i+1))) := by
  simp only [limitCost, finiteCost_eq]

/-- The full limit expressed using only costs of finite arrays of lattice coordinates. -/
theorem convergence_to_finite_infimum :
    Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2))) atTop
      (𝓝 (sInf (Set.range (fun i : ℕ => (finiteCost (i+1) : ℝ) /
        (((i+1 : ℕ) : ℝ) * Real.sqrt ((i+1 : ℕ) : ℝ)))))) := by
  have hc := matchsticks_rpow
  rw [finite_formula] at hc
  exact hc

end Stick

#print axioms Stick.main
#print axioms Stick.matchsticks_tendsto
#print axioms Stick.limit_formula

#print axioms Stick.finite_formula
#print axioms Stick.convergence_to_finite_infimum
