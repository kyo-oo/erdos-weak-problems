/- Extend Erdos711.AssignOk by a six-key obstruction. The modulus shift
2240 makes the simultaneous congruences polynomial in a free parameter.
Each of the six quotients below is a certificate for one congruence. -/
namespace SixKeys711

def AssignOk (n m F : Nat) (a : Nat → Nat) : Prop :=
  (∀ k, 1 ≤ k → k ≤ n → k ∣ a k ∧ m < a k ∧ a k < m + F) ∧
  (∀ i, 1 ≤ i → i ≤ n → ∀ j, 1 ≤ j → j ≤ n → a i = a j → i = j)

private theorem twoSlots {m a p b F : Nat} (h : p ∣ m+b) (hs : b ≤ p)
    (hend : F ≤ b+2*p) (ha : p ∣ a) (hl : m < a) (hu : a < m+F) :
    a = m+b ∨ a = m+b+p := by
  by_cases h1 : a < m+b
  · have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub h ha) (by omega)
    omega
  · by_cases h2 : a = m+b
    · exact Or.inl h2
    · have := Nat.eq_of_dvd_of_lt_two_mul (a := a-(m+b)) (by omega)
        (Nat.dvd_sub ha h) (by omega)
      omega

def start (t : Nat) := 2210172592 + 841556260475*t^1 + 132980603454720*t^2 + 11162526921728000*t^3 + 524981356462080000*t^4 + 13116731503411200000*t^5 + 136024580476108800000*t^6

set_option maxHeartbeats 3000000 in
theorem obstruction (t n : Nat) (hn : 2240*t+43 ≤ n) :
    ¬ ∃ a, AssignOk n (start t) (6720*t+87) a := by
  rintro ⟨a, ha, hi⟩
  have d43 : 2240*t+43 ∣ start t + (2240*t+17) := by
    refine ⟨51399363 + 16893527665*t^1 + 2212537243840*t^2 + 144335895244800*t^3 + 4689975607296000*t^4 + 60725259141120000*t^5, ?_⟩
    unfold start
    grind
  obtain ⟨v43, l43, u43⟩ := ha (2240*t+43) (by omega) (by omega)
  have a43 := twoSlots (F := 6720*t+87) d43 (by omega) (by omega) v43 l43 u43
  have d41 : 2240*t+41 ∣ start t + (2240*t+17) := by
    refine ⟨53906649 + 17580618755*t^1 + 2282927254720*t^2 + 147530972467200*t^3 + 4744194588672000*t^4 + 60725259141120000*t^5, ?_⟩
    unfold start
    grind
  obtain ⟨v41, l41, u41⟩ := ha (2240*t+41) (by omega) (by omega)
  have a41 := twoSlots (F := 6720*t+87) d41 (by omega) (by omega) v41 l41 u41
  have d37 : 2240*t+37 ∣ start t + (2240*t+23) := by
    refine ⟨59734395 + 19128411295*t^1 + 2436026004160*t^2 + 154211585740800*t^3 + 4852632551424000*t^4 + 60725259141120000*t^5, ?_⟩
    unfold start
    grind
  obtain ⟨v37, l37, u37⟩ := ha (2240*t+37) (by omega) (by omega)
  have a37 := twoSlots (F := 6720*t+87) d37 (by omega) (by omega) v37 l37 u37
  have d35 : 2240*t+35 ∣ start t + (2240*t+23) := by
    refine ⟨63147789 + 20003006153*t^1 + 2519253419200*t^2 + 157697121792000*t^3 + 4906851532800000*t^4 + 60725259141120000*t^5, ?_⟩
    unfold start
    grind
  obtain ⟨v35, l35, u35⟩ := ha (2240*t+35) (by omega) (by omega)
  have a35 := twoSlots (F := 6720*t+87) d35 (by omega) (by omega) v35 l35 u35
  have d31 : 2240*t+31 ∣ start t + (2240*t+29) := by
    refine ⟨71295891 + 21995273125*t^1 + 2700361021120*t^2 + 164958652723200*t^3 + 5015289495552000*t^4 + 60725259141120000*t^5, ?_⟩
    unfold start
    grind
  obtain ⟨v31, l31, u31⟩ := ha (2240*t+31) (by omega) (by omega)
  have a31 := twoSlots (F := 6720*t+87) d31 (by omega) (by omega) v31 l31 u31
  have d29 : 2240*t+29 ∣ start t + (2240*t+29) := by
    refine ⟨76212849 + 23132395895*t^1 + 2798759884480*t^2 + 168734647603200*t^3 + 5069508476928000*t^4 + 60725259141120000*t^5, ?_⟩
    unfold start
    grind
  obtain ⟨v29, l29, u29⟩ := ha (2240*t+29) (by omega) (by omega)
  have a29 := twoSlots (F := 6720*t+87) d29 (by omega) (by omega) v29 l29 u29
  have h41_43 : a (2240*t+41) ≠ a (2240*t+43) := by
    intro h
    have := hi _ (by omega) (by omega) _ (by omega) (by omega) h
    omega
  have h37_43 : a (2240*t+37) ≠ a (2240*t+43) := by
    intro h
    have := hi _ (by omega) (by omega) _ (by omega) (by omega) h
    omega
  have h35_41 : a (2240*t+35) ≠ a (2240*t+41) := by
    intro h
    have := hi _ (by omega) (by omega) _ (by omega) (by omega) h
    omega
  have h35_37 : a (2240*t+35) ≠ a (2240*t+37) := by
    intro h
    have := hi _ (by omega) (by omega) _ (by omega) (by omega) h
    omega
  have h31_43 : a (2240*t+31) ≠ a (2240*t+43) := by
    intro h
    have := hi _ (by omega) (by omega) _ (by omega) (by omega) h
    omega
  have h31_37 : a (2240*t+31) ≠ a (2240*t+37) := by
    intro h
    have := hi _ (by omega) (by omega) _ (by omega) (by omega) h
    omega
  have h29_41 : a (2240*t+29) ≠ a (2240*t+41) := by
    intro h
    have := hi _ (by omega) (by omega) _ (by omega) (by omega) h
    omega
  have h29_35 : a (2240*t+29) ≠ a (2240*t+35) := by
    intro h
    have := hi _ (by omega) (by omega) _ (by omega) (by omega) h
    omega
  have h29_31 : a (2240*t+29) ≠ a (2240*t+31) := by
    intro h
    have := hi _ (by omega) (by omega) _ (by omega) (by omega) h
    omega
  omega

theorem uniform (n : Nat) (hn : 43 ≤ n) :
    ∃ m, 0 < m ∧ ¬ ∃ a, AssignOk n m (3*n-6759) a := by
  let t := (n-43)/2240
  have ht : 2240*t+43 ≤ n ∧ 3*n-6759 ≤ 6720*t+87 := by unfold t; omega
  refine ⟨start t, by unfold start; omega, ?_⟩
  rintro ⟨a, ha, hi⟩
  apply obstruction t n ht.1
  refine ⟨a, ?_, hi⟩
  intro k h1 h2
  obtain ⟨d, l, u⟩ := ha k h1 h2
  exact ⟨d, l, by omega⟩

#print axioms obstruction
#print axioms uniform
end SixKeys711
