import GainKernel

/-! Exact extra exponents 6 through 10. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_006 : ∀ a, a % 2^7 = 10 → ExactGain a 6 :=
  certify 10 6 6
    [1, 3]
    (by decide +kernel) (by decide +kernel)

theorem realizes_006 : Column 6 :=
  ⟨10, by decide +kernel, class_006⟩

theorem class_007 : ∀ a, a % 2^8 = 40 → ExactGain a 7 :=
  certify 40 7 8
    [1, 3, 4, 6]
    (by decide +kernel) (by decide +kernel)

theorem realizes_007 : Column 7 :=
  ⟨40, by decide +kernel, class_007⟩

theorem class_008 : ∀ a, a % 2^9 = 152 → ExactGain a 8 :=
  certify 152 8 8
    [1, 3, 4, 7]
    (by decide +kernel) (by decide +kernel)

theorem realizes_008 : Column 8 :=
  ⟨152, by decide +kernel, class_008⟩

theorem class_009 : ∀ a, a % 2^10 = 120 → ExactGain a 9 :=
  certify 120 9 8
    [1, 3, 5, 6]
    (by decide +kernel) (by decide +kernel)

theorem realizes_009 : Column 9 :=
  ⟨120, by decide +kernel, class_009⟩

theorem class_010 : ∀ a, a % 2^11 = 376 → ExactGain a 10 :=
  certify 376 10 8
    [1, 3, 5, 6]
    (by decide +kernel) (by decide +kernel)

theorem realizes_010 : Column 10 :=
  ⟨376, by decide +kernel, class_010⟩

theorem band_006 (g : Nat) (lo : 6 ≤ g) (hi : g ≤ 10) : Column g := by
  have hs : g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_006
  · exact realizes_007
  · exact realizes_008
  · exact realizes_009
  · exact realizes_010

#print axioms band_006
end Gain404
