import Proofs.Stage4

/- Fourth stage: the density of the undecided integers.

   The fourth-stage cover (Proofs/Stage4.lean) solves every integer n at least two
   whose residue modulo 38798760 = 9240 * 13 * 17 * 19 is not residual.  This module
   counts the integers the cover leaves undecided: the n with n % 24 = 1 and
   Residual4 (n % 38798760) = true.

   A record d of base class s puts the index i in its tables when each of the
   residues i % 13, i % 17 and i % 19 is allowed (InTables4).  The Chinese remainder
   theorem identifies the indices below 4199 = 13 * 17 * 19 with the triples of
   residues, so the number of indices in the tables is the product of the numbers
   of allowed residues (count_product, checked by a kernel enumeration of the
   36 * 4199 indices).  The lifts s + 9240 * i of these indices are distinct below
   the period, because the base classes of the records are distinct, and they are
   exactly the residual residues below the period (period_count); their number is
   the sum of the products, 45115 (residual_count).  The residue of an integer
   recurs with the period, so a range holds the count of its complete periods plus
   at most one further period (residual_bound); below complete periods the count is
   exactly 45115 per period (residual_exact).  The result:

   - at most 45115 * (N / 38798760 + 1) integers below N + 1 are undecided;

   - a period of 38798760 integers holds 45115 undecided integers: a fraction
     between 116 / 100000 and 117 / 100000 (about 0.116 percent) of all integers;

   - the undecided integers are one mod twenty four (residual_mod24) and a period
     holds 38798760 / 24 = 1616615 integers one mod twenty four (mod24_count), so
     at most 45115 / 1616615 = 45115 * 24 / 38798760 of them are undecided: a
     fraction between 2790 / 100000 and 2791 / 100000 (about 2.79 percent).

   Every statement is unconditional.  Lean core only, in the style of
   Proofs/Stage4.lean. -/
namespace Nine.Density
open Nine.Cover Nine.Stage4Data Nine.Stage4

set_option maxHeartbeats 32000000

/-! ## Counting over lists and ranges -/

/-- The number of elements of a list on which a Boolean predicate holds. -/
def countB (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: l => countB p l + (if p a = true then 1 else 0)

/-- The head of a list counts when the predicate holds. -/
theorem countB_cons_eq (p : Nat → Bool) (a : Nat) (l : List Nat) :
    countB p (a :: l) = countB p l + (if p a = true then 1 else 0) := rfl

/-- Pointwise equal predicates count the same. -/
theorem countB_congr (p q : Nat → Bool) : ∀ (l : List Nat), (∀ x ∈ l, p x = q x) →
    countB p l = countB (q) (l) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    rw [countB_cons_eq, countB_cons_eq, h a (List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- The count over an appended list is the sum of the counts. -/
theorem countB_append (p : Nat → Bool) : ∀ (l₁ l₂ : List Nat),
    countB p (l₁ ++ l₂) = countB p l₁ + countB p l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂
    rw [List.nil_append, show countB p ([] : List Nat) = 0 from rfl, Nat.zero_add]
  | cons a l ih =>
    intro l₂
    rw [List.cons_append, countB_cons_eq, countB_cons_eq, ih l₂]
    omega

/-- The count over a mapped list is the count of the composed predicate. -/
theorem countB_map (q : Nat → Bool) (f : Nat → Nat) : ∀ (l : List Nat),
    countB q (l.map f) = countB (fun x => q (f x)) l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, countB_cons_eq, countB_cons_eq, ih]

/-- A range of length m, shifted by a, is a mapped range. -/
theorem range_add_map (m : Nat) : ∀ a : Nat,
    List.range (a + m) = List.range a ++ (List.range m).map (fun j => a + j) := by
  induction m with
  | zero => intro a; simp
  | succ m ih =>
    intro a
    have h1 : a + (m + 1) = a + m + 1 := by omega
    simp only [h1, List.range_succ, ih a, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc]

/-- The count over a range splits at a shift. -/
theorem countB_range_add (q : Nat → Bool) (a m : Nat) :
    countB q (List.range (a + m)) =
      countB q (List.range a) + countB (fun j => q (a + j)) (List.range m) := by
  rw [range_add_map m a, countB_append, countB_map]

/-- A longer range counts at least as much. -/
theorem countB_range_le (q : Nat → Bool) (m n : Nat) :
    countB q (List.range m) ≤ countB q (List.range (m + n)) := by
  rw [countB_range_add]
  omega

/-- A predicate with period P: the count below k periods. -/
theorem countB_periodic (P : Nat) (q : Nat → Bool) (hper : ∀ k r, q (P * k + r) = q r) (k : Nat) :
    countB q (List.range (P * k)) = countB q (List.range P) * k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, List.range_zero]
    rfl
  | succ k ih =>
    rw [Nat.mul_succ P k, countB_range_add,
      countB_congr (fun j => q (P * k + j)) q (List.range P) (fun j _ => hper k j), ih,
      Nat.mul_succ (countB q (List.range P)) k]

/-- A predicate with period P: the count below N is at most the count of the
    complete periods of N plus the count of the incomplete last one. -/
theorem countB_periodic_le (P : Nat) (q : Nat → Bool) (hper : ∀ k r, q (P * k + r) = q r) (N : Nat) :
    countB q (List.range N) ≤ countB q (List.range P) * (N / P) + countB q (List.range (N % P)) := by
  have h1 : List.range N = List.range (P * (N / P) + N % P) :=
    congrArg List.range (Nat.div_add_mod N P).symm
  rw [h1, countB_range_add,
    countB_congr (fun j => q (P * (N / P) + j)) q (List.range (N % P)) (fun j _ => hper (N / P) j),
    countB_periodic P q hper (N / P)]
  exact Nat.le_refl _

/-- Filtering keeps the head when the predicate holds. -/
theorem filter_cons_eq (p : Nat → Bool) (a : Nat) (l : List Nat) :
    (a :: l).filter p = if p a = true then a :: l.filter p else l.filter p := by
  cases hpa : p a with
  | true => rw [List.filter_cons_of_pos hpa]; simp [hpa]
  | false => rw [List.filter_cons_of_neg (by simp [hpa])]; simp [hpa]

/-- The count of a predicate is the length of the filtered list. -/
theorem length_filter_countB (p : Nat → Bool) : ∀ (l : List Nat), (l.filter p).length = countB p l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [filter_cons_eq, countB_cons_eq]
    cases hpa : p a with
    | true => simp [hpa, ih]
    | false => simp [hpa, ih]

/-! ## Lists without repetition -/

/-- A member of a list splits the list around it. -/
theorem append_of_mem (a : Nat) : ∀ (l : List Nat), a ∈ l → ∃ s t, l = s ++ a :: t := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons b l ih =>
    intro h
    rcases List.mem_cons.mp h with hba | h
    · subst hba
      exact ⟨[], l, rfl⟩
    · obtain ⟨s, t, ht⟩ := ih h
      exact ⟨b :: s, t, by rw [ht, List.cons_append]⟩

/-- A list without repetition inside another list is at most as long. -/
theorem length_le_of_subset : ∀ (l₁ : List Nat), l₁.Nodup → ∀ l₂ : List Nat,
    (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ l₂ _; simp
  | cons a l ih =>
    intro hnd l₂ hsub
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    obtain ⟨s, t, hlt⟩ := append_of_mem a l₂ (hsub a (List.mem_cons_self))
    have hsub' : ∀ x ∈ l, x ∈ s ++ t := by
      intro x hx
      have hxl : x ∈ s ++ a :: t := by rw [← hlt]; exact hsub x (List.mem_cons_of_mem a hx)
      rcases List.mem_append.mp hxl with hx' | hx'
      · exact List.mem_append.mpr (Or.inl hx')
      · rcases List.mem_cons.mp hx' with hxa | hx'
        · rw [hxa] at hx; exact absurd hx ha
        · exact List.mem_append.mpr (Or.inr hx')
    have hlen := ih hl (s ++ t) hsub'
    rw [List.length_append] at hlen
    rw [hlt, List.length_append, List.length_cons, List.length_cons]
    omega

/-- Appending lists without repetition and without common members. -/
theorem nodup_append : ∀ (l₁ l₂ : List Nat), l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) →
    (l₁ ++ l₂).Nodup := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ h₂ _; exact h₂
  | cons a l ih =>
    intro l₂ h₁ h₂ hd
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h₁
    have han : a ∉ l ++ l₂ := by
      intro hmem
      rcases List.mem_append.mp hmem with h | h
      · exact ha h
      · exact hd a (List.mem_cons_self) h
    rw [List.cons_append]
    exact List.nodup_cons.mpr ⟨han, ih l₂ hl h₂ (fun x hx => hd x (List.mem_cons_of_mem a hx))⟩

/-- The image of an injective function on a list without repetition. -/
theorem nodup_map (f : Nat → Nat) (hf : ∀ x y, f x = f y → x = y) : ∀ (l : List Nat),
    l.Nodup → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih hl⟩
    intro hmem
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    rw [hf x a hfx] at hx
    exact ha hx

/-- A filtered list without repetition stays without repetition. -/
theorem nodup_filter (p : Nat → Bool) : ∀ (l : List Nat), l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    cases hpa : p a with
    | true =>
      have he : (a :: l).filter p = a :: l.filter p := by rw [filter_cons_eq]; simp [hpa]
      rw [he]
      exact List.nodup_cons.mpr ⟨fun hmem => ha (List.mem_filter.mp hmem).1, ih hl⟩
    | false =>
      have he : (a :: l).filter p = l.filter p := by rw [filter_cons_eq]; simp [hpa]
      rw [he]
      exact ih hl

/-- A range is without repetition. -/
theorem range_nodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ]
    refine nodup_append _ _ ih (by simp) ?_
    intro x hx hmem
    have hxn : x = n := List.mem_singleton.mp hmem
    rw [hxn] at hx
    have hlt := List.mem_range.mp hx
    omega

/-- The count over a range is the length of a list without repetition whose
    members are exactly the elements below the bound that satisfy the predicate. -/
theorem countB_range_eq_length (p : Nat → Bool) (L : List Nat) (n : Nat) (hL : L.Nodup)
    (hsub : ∀ x ∈ L, x < n ∧ p x = true) (hmem : ∀ x, x < n → p x = true → x ∈ L) :
    countB p (List.range n) = L.length := by
  have hF : ((List.range n).filter p).Nodup := nodup_filter p _ (range_nodup n)
  have h1 : ∀ x ∈ (List.range n).filter p, x ∈ L := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    exact hmem x (List.mem_range.mp hx1) hx2
  have h2 : ∀ x ∈ L, x ∈ (List.range n).filter p := fun x hx =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (hsub x hx).1, (hsub x hx).2⟩
  have hle1 := length_le_of_subset _ hF _ h1
  have hle2 := length_le_of_subset _ hL _ h2
  have hlen : ((List.range n).filter p).length = countB p (List.range n) :=
    length_filter_countB p _
  rw [← hlen]
  omega

/-- Pointwise equal functions sum equally over a list of records. -/
theorem sum_map_congr (f g : Class4 → Nat) : ∀ (l : List Class4), (∀ d ∈ l, f d = g d) →
    (l.map f).sum = (l.map g).sum := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons d l ih =>
    intro h
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h d List.mem_cons_self,
      ih (fun e he => h e (List.mem_cons_of_mem d he))]

/-! ## The residual residues of one period -/

/-- The indices of a record that lie in all three tables. -/
def idx4 (d : Class4) : List Nat := (List.range 4199).filter (fun i => InTables4 d i)

/-- The residues below the period of the indices of a record. -/
def lifts4 (d : Class4) : List Nat := (idx4 d).map (fun i => d.s + 9240 * i)

/-- The residues below the period of the indices of a list of records. -/
def liftsOf4 : List Class4 → List Nat
  | [] => []
  | d :: l => lifts4 d ++ liftsOf4 l

/-- An index in the tables of a record lifts to a member of the lifts. -/
theorem mem_lifts4 {d : Class4} {i : Nat} (hi : i < 4199) (ht : InTables4 d i = true) :
    d.s + 9240 * i ∈ lifts4 d :=
  List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, ht⟩, rfl⟩

/-- A member of the lifts of a record is the lift of an index in the tables. -/
theorem lifts4_mem {d : Class4} {x : Nat} (h : x ∈ lifts4 d) :
    ∃ i, i < 4199 ∧ InTables4 d i = true ∧ x = d.s + 9240 * i := by
  obtain ⟨i, hi, hxi⟩ := List.mem_map.mp h
  obtain ⟨hir, hit⟩ := List.mem_filter.mp hi
  exact ⟨i, List.mem_range.mp hir, hit, hxi.symm⟩

/-- The members of the lifts of a list of records. -/
theorem liftsOf4_mem_iff (x : Nat) : ∀ (l : List Class4),
    x ∈ liftsOf4 l ↔ ∃ d, d ∈ l ∧ x ∈ lifts4 d := by
  intro l
  induction l with
  | nil =>
    rw [show liftsOf4 [] = ([] : List Nat) from rfl]
    constructor
    · intro h; cases h
    · intro ⟨d, hd, _⟩; cases hd
  | cons d l ih =>
    rw [show liftsOf4 (d :: l) = lifts4 d ++ liftsOf4 l from rfl, List.mem_append]
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨d, List.mem_cons_self, h⟩
      · obtain ⟨e, he, hx⟩ := ih.mp h
        exact ⟨e, List.mem_cons_of_mem d he, hx⟩
    · intro ⟨e, he, hx⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl hx
      · exact Or.inr (ih.mpr ⟨e, he, hx⟩)

/-- The number of lifts of a list of records. -/
theorem liftsOf4_length : ∀ l : List Class4,
    (liftsOf4 l).length = (l.map (fun d => (lifts4 d).length)).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [show liftsOf4 (d :: l) = lifts4 d ++ liftsOf4 l from rfl, List.length_append,
      List.map_cons, List.sum_cons, ih]

/-- The lifts of a record are without repetition. -/
theorem lifts4_nodup (d : Class4) : (lifts4 d).Nodup := by
  have hf : ∀ x y : Nat, d.s + 9240 * x = d.s + 9240 * y → x = y := by
    intro x y h
    omega
  exact nodup_map (fun i => d.s + 9240 * i) hf _ (nodup_filter _ _ (range_nodup 4199))

/-- The lifts of records with distinct base classes below 9240 are without
    repetition. -/
theorem liftsOf4_nodup : ∀ (l : List Class4), (∀ d ∈ l, d.s < 9240) →
    (l.map (fun d => d.s)).Nodup → (liftsOf4 l).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp [liftsOf4]
  | cons d l ih =>
    intro hlt hnd
    have hnd' : (d.s :: l.map (fun d => d.s)).Nodup := hnd
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd'
    have hdisj : ∀ x ∈ lifts4 d, x ∉ liftsOf4 l := by
      intro x hx hxL
      obtain ⟨i, _, _, hxi⟩ := lifts4_mem hx
      obtain ⟨e, he, hxL'⟩ := (liftsOf4_mem_iff x l).mp hxL
      obtain ⟨j, _, _, hxe⟩ := lifts4_mem hxL'
      have h1 : d.s < 9240 := hlt d List.mem_cons_self
      have h2 : e.s < 9240 := hlt e (List.mem_cons_of_mem d he)
      have hs : d.s = e.s := by omega
      exact ha (List.mem_map.mpr ⟨e, he, hs.symm⟩)
    rw [show liftsOf4 (d :: l) = lifts4 d ++ liftsOf4 l from rfl]
    exact nodup_append _ _ (lifts4_nodup d)
      (ih (fun e he => hlt e (List.mem_cons_of_mem d he)) hl) hdisj

/-! ## The records -/

-- Every record has its base class below 9240, among the residual classes, and the
-- base classes of the records are distinct.
theorem data4_s_lt : ∀ d ∈ data4, d.s < 9240 := by decide

theorem data4_s_res : ∀ d ∈ data4, d.s ∈ residualClasses := by decide

theorem data4_s_nodup : (data4.map (fun d => d.s)).Nodup := by decide

-- The Chinese remainder theorem for the tables of a record: an index below
-- 4199 = 13 * 17 * 19 is a triple of residues, so the indices with all three
-- residues allowed are |a13| * |a17| * |a19| in number.  The kernel enumerates the
-- 36 * 4199 indices, with three List.getD of at most nineteen steps and three
-- remainders per index (enum4 in Proofs/Stage4.lean enumerates the same indices
-- against the face progressions).  The shapes of the tables enter through the
-- records: for a list longer than its prime the statement fails, so the records
-- are hypotheses.
set_option maxRecDepth 400000 in
theorem count_product (d : Class4) (hd : d ∈ data4) :
    countB (fun i =>
      d.a13.getD (i % 13) false && d.a17.getD (i % 17) false && d.a19.getD (i % 19) false) (List.range 4199)
      = d.a13.count true * d.a17.count true * d.a19.count true := by
  have h : ∀ e ∈ data4,
      countB (fun i =>
        e.a13.getD (i % 13) false && e.a17.getD (i % 17) false && e.a19.getD (i % 19) false) (List.range 4199)
        = e.a13.count true * e.a17.count true * e.a19.count true := by decide
  exact h d hd

/-- The products of the thirty six records add up to 45115. -/
theorem residual_count :
    (data4.map (fun d => d.a13.count true * d.a17.count true * d.a19.count true)).sum = 45115 := by
  decide

/-- The lifts of a record: one per index in the tables. -/
theorem lifts4_length_product : ∀ d ∈ data4,
    (lifts4 d).length = d.a13.count true * d.a17.count true * d.a19.count true := by
  intro d hd
  have h1 : (lifts4 d).length = (idx4 d).length := List.length_map _
  have h2 : (idx4 d).length = countB (fun i => InTables4 d i) (List.range 4199) :=
    length_filter_countB _ _
  rw [h1, h2]
  exact count_product d hd

/-- One period holds exactly 45115 residual residues: the lifts of the indices in
    the tables of the records. -/
theorem period_count : countB (fun r => Residual4 r) (List.range 38798760) = 45115 := by
  have hL : (liftsOf4 data4).Nodup := liftsOf4_nodup data4 data4_s_lt data4_s_nodup
  have hsub : ∀ x ∈ liftsOf4 data4, x < 38798760 ∧ Residual4 x = true := by
    intro x hx
    obtain ⟨d, hd, hx'⟩ := (liftsOf4_mem_iff x data4).mp hx
    obtain ⟨i, hi, ht, hxi⟩ := lifts4_mem hx'
    have hs : d.s < 9240 := data4_s_lt d hd
    have hmod : x % 9240 = d.s := by omega
    have hdiv : x / 9240 = i := by omega
    refine ⟨by omega, ?_⟩
    unfold Residual4
    have hd1 : decide (d.s = x % 9240) = true := decide_eq_true hmod.symm
    exact List.any_eq_true.mpr ⟨d, hd, by rw [hd1, hdiv, ht]; rfl⟩
  have hmem : ∀ x, x < 38798760 → Residual4 x = true → x ∈ liftsOf4 data4 := by
    intro x hx hr
    unfold Residual4 at hr
    obtain ⟨d, hd, hx'⟩ := List.any_eq_true.mp hr
    have hds' : d.s = x % 9240 := by
      cases hA : decide (d.s = x % 9240) with
      | true => exact of_decide_eq_true hA
      | false => rw [hA] at hx'; exact Bool.noConfusion hx'
    rw [decide_eq_true hds'] at hx'
    have ht : InTables4 d (x / 9240) = true := by
      cases hB : InTables4 d (x / 9240) with
      | true => rfl
      | false => rw [hB] at hx'; exact Bool.noConfusion hx'
    have hi : x / 9240 < 4199 := by omega
    have hsplit : x % 9240 + 9240 * (x / 9240) = x := Nat.mod_add_div x 9240
    have hxq : x = d.s + 9240 * (x / 9240) := by omega
    have hxi : x ∈ lifts4 d := by
      have hlift := mem_lifts4 (d := d) hi ht
      rw [← hxq] at hlift
      exact hlift
    exact (liftsOf4_mem_iff x data4).mpr ⟨d, hd, hxi⟩
  rw [countB_range_eq_length (fun r => Residual4 r) (liftsOf4 data4) 38798760 hL hsub hmem,
    liftsOf4_length,
    sum_map_congr (fun d => (lifts4 d).length)
      (fun d => d.a13.count true * d.a17.count true * d.a19.count true) data4 lifts4_length_product]
  exact residual_count

/-! ## The density bound -/

/-- Every integer whose residue modulo the period is residual is one mod twenty
    four: its base class is one of the residual classes. -/
theorem residual_mod24 (n : Nat) (h : Residual4 (n % 38798760) = true) : n % 24 = 1 := by
  have hm : (n % 38798760) % 9240 = n % 9240 :=
    Nat.mod_mod_of_dvd (c := 9240) (b := 38798760) n (by decide)
  unfold Residual4 at h
  obtain ⟨d, hd, hx⟩ := List.any_eq_true.mp h
  have hds : d.s = n % 38798760 % 9240 := by
    cases hA : decide (d.s = n % 38798760 % 9240) with
    | true => exact of_decide_eq_true hA
    | false => rw [hA] at hx; exact Bool.noConfusion hx
  have hds' : d.s = n % 9240 := by rw [← hm]; exact hds
  have hs : d.s ∈ residualClasses := data4_s_res d hd
  have hm24 : n % 9240 % 24 = n % 24 := Nat.mod_mod_of_dvd (c := 24) (b := 9240) n (by decide)
  rw [← hm24, ← hds']
  exact Stage2.residual_classes_mod24 d.s hs

/-- The residue of an integer recurs with the period. -/
theorem residual_period (k r : Nat) :
    Residual4 ((38798760 * k + r) % 38798760) = Residual4 (r % 38798760) := by
  rw [Nat.add_comm (38798760 * k) r, mod_shift r 38798760 k 38798760 (Nat.dvd_refl 38798760)]

/-- An integer with a residual residue is one mod twenty four, so the undecided
    integers are exactly the integers with a residual residue. -/
theorem undecided4_eq (n : Nat) :
    (decide (n % 24 = 1) && Residual4 (n % 38798760)) = Residual4 (n % 38798760) := by
  cases hr : Residual4 (n % 38798760) with
  | true => simp only [hr, decide_eq_true (residual_mod24 n hr), Bool.and_true]
  | false => simp only [hr, Bool.and_false]

/-- One period holds 45115 residual residues. -/
theorem period_count' :
    countB (fun r => Residual4 (r % 38798760)) (List.range 38798760) = 45115 := by
  rw [countB_congr (fun r => Residual4 (r % 38798760)) (fun r => Residual4 r) (List.range 38798760)
      (fun r hr => by rw [Nat.mod_eq_of_lt (List.mem_range.mp hr)]),
    period_count]

/-- The density bound: at most 45115 * (N / 38798760 + 1) integers below N + 1 are
    undecided, the incomplete last period included. -/
theorem residual_bound (N : Nat) :
    countB (fun n => decide (n % 24 = 1) && Residual4 (n % 38798760)) (List.range (N + 1))
      ≤ 45115 * (N / 38798760 + 1) := by
  rw [countB_congr (fun n => decide (n % 24 = 1) && Residual4 (n % 38798760))
      (fun n => Residual4 (n % 38798760)) (List.range (N + 1)) (fun n _ => undecided4_eq n)]
  have hle := countB_periodic_le 38798760 (fun n => Residual4 (n % 38798760)) residual_period (N + 1)
  have hmono : countB (fun n => Residual4 (n % 38798760)) (List.range ((N + 1) % 38798760))
      ≤ countB (fun n => Residual4 (n % 38798760)) (List.range 38798760) := by
    have h := countB_range_le (fun n => Residual4 (n % 38798760)) ((N + 1) % 38798760)
      (38798760 - (N + 1) % 38798760)
    rw [show (N + 1) % 38798760 + (38798760 - (N + 1) % 38798760) = 38798760 from by omega] at h
    exact h
  rw [period_count'] at hle hmono
  by_cases hM : (N + 1) % 38798760 = 0
  · have hb : countB (fun n => Residual4 (n % 38798760)) (List.range ((N + 1) % 38798760)) = 0 := by
      rw [hM, List.range_zero]
      rfl
    rw [hb] at hle
    omega
  · omega

/-- Below a number of complete periods the undecided integers are exactly 45115
    per period. -/
theorem residual_exact (k : Nat) :
    countB (fun n => decide (n % 24 = 1) && Residual4 (n % 38798760)) (List.range (38798760 * k))
      = 45115 * k := by
  rw [countB_congr (fun n => decide (n % 24 = 1) && Residual4 (n % 38798760))
      (fun n => Residual4 (n % 38798760)) (List.range (38798760 * k)) (fun n _ => undecided4_eq n),
    countB_periodic 38798760 (fun n => Residual4 (n % 38798760)) residual_period k,
    period_count']

/-- An integer is undecided by the cover when it is one mod twenty four and its
    residue modulo the period is residual. -/
def Undecided4 (n : Nat) : Bool := decide (n % 24 = 1) && Residual4 (n % 38798760)

/-- The number of undecided integers below N + 1 is at most 45115 per complete
    period and one incomplete one. -/
theorem undecided4_count (N : Nat) :
    countB Undecided4 (List.range (N + 1)) ≤ 45115 * (N / 38798760 + 1) :=
  residual_bound N

/-- The undecided integers below a number of complete periods. -/
theorem undecided4_exact (k : Nat) : countB Undecided4 (List.range (38798760 * k)) = 45115 * k :=
  residual_exact k

/-- Every block of one period holds exactly 45115 undecided integers. -/
theorem undecided4_block (k : Nat) :
    countB Undecided4 (List.range (38798760 * (k + 1))) =
      countB Undecided4 (List.range (38798760 * k)) + 45115 := by
  rw [undecided4_exact (k + 1), undecided4_exact k]
  omega

/-- Up to the incomplete last period, the undecided integers below N + 1 are at
    most a 45115 / 38798760 fraction of all integers below N + 1. -/
theorem undecided4_fraction (N : Nat) :
    countB Undecided4 (List.range (N + 1)) * 38798760 ≤ 45115 * (N + 38798760) := by
  have h := undecided4_count N
  omega

/-- One block of twenty four holds one integer one mod twenty four. -/
theorem mod24_period : countB (fun n => decide (n % 24 = 1)) (List.range 24) = 1 := by decide

/-- Below a number of complete periods the integers one mod twenty four are
    1616615 per period. -/
theorem mod24_count (k : Nat) :
    countB (fun n => decide (n % 24 = 1)) (List.range (38798760 * k)) = 1616615 * k := by
  have hper : ∀ j r : Nat, decide ((24 * j + r) % 24 = 1) = decide (r % 24 = 1) := by
    intro j r
    rw [Nat.add_comm (24 * j) r, mod_shift r 24 j 24 (Nat.dvd_refl 24)]
  rw [(by omega : 38798760 * k = 24 * (1616615 * k)),
    countB_periodic 24 (fun n => decide (n % 24 = 1)) hper (1616615 * k), mod24_period]
  omega

/-- The fractions of the undecided integers: 45115 / 38798760 lies between
    116 / 100000 and 117 / 100000, and 45115 * 24 / 38798760 lies between
    2790 / 100000 and 2791 / 100000. -/
theorem density_decimals :
    116 * 38798760 < 45115 * 100000 ∧ 45115 * 100000 < 117 * 38798760 ∧
      2790 * 38798760 < 45115 * 24 * 100000 ∧ 45115 * 24 * 100000 < 2791 * 38798760 := by
  decide

/-- Below a number of complete periods the undecided integers are at most a
    117 / 100000 fraction of all integers, and at most a 2791 / 100000 fraction of
    the integers one mod twenty four. -/
theorem undecided4_density (k : Nat) :
    countB Undecided4 (List.range (38798760 * k)) * 100000 ≤ 117 * (List.range (38798760 * k)).length ∧
      countB Undecided4 (List.range (38798760 * k)) * 100000
        ≤ 2791 * countB (fun n => decide (n % 24 = 1)) (List.range (38798760 * k)) := by
  rw [undecided4_exact, mod24_count, List.length_range]
  omega

#print axioms countB_cons_eq
#print axioms countB_congr
#print axioms countB_append
#print axioms countB_map
#print axioms range_add_map
#print axioms countB_range_add
#print axioms countB_range_le
#print axioms countB_periodic
#print axioms countB_periodic_le
#print axioms filter_cons_eq
#print axioms length_filter_countB
#print axioms append_of_mem
#print axioms length_le_of_subset
#print axioms nodup_append
#print axioms nodup_map
#print axioms nodup_filter
#print axioms range_nodup
#print axioms countB_range_eq_length
#print axioms sum_map_congr
#print axioms mem_lifts4
#print axioms lifts4_mem
#print axioms liftsOf4_mem_iff
#print axioms liftsOf4_length
#print axioms lifts4_nodup
#print axioms liftsOf4_nodup
#print axioms data4_s_lt
#print axioms data4_s_res
#print axioms data4_s_nodup
#print axioms count_product
#print axioms residual_count
#print axioms lifts4_length_product
#print axioms period_count
#print axioms residual_mod24
#print axioms residual_period
#print axioms undecided4_eq
#print axioms period_count'
#print axioms residual_bound
#print axioms residual_exact
#print axioms undecided4_count
#print axioms undecided4_exact
#print axioms undecided4_block
#print axioms undecided4_fraction
#print axioms mod24_period
#print axioms mod24_count
#print axioms density_decimals
#print axioms undecided4_density

end Nine.Density
