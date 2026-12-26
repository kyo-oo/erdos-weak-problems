import GainKernel

/-! Exact extra exponents 81 through 85. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_081 : ∀ a, a % 2^82 = 23474 → ExactGain a 81 :=
  certify 23474 81 78
    [1, 3, 6, 8, 10, 11, 12, 17, 18, 20, 23, 25, 28, 29, 30, 33, 34, 35, 38, 39, 40, 44, 49, 51, 52, 55, 56, 62, 64, 66, 67, 69, 70, 71, 74, 75, 77]
    (by decide +kernel) (by decide +kernel)

theorem realizes_081 : Column 81 :=
  ⟨23474, by decide +kernel, class_081⟩

theorem class_082 : ∀ a, a % 2^83 = 20590 → ExactGain a 82 :=
  certify 20590 82 82
    [1, 2, 9, 10, 14, 16, 18, 20, 25, 28, 31, 33, 34, 35, 37, 38, 39, 43, 44, 45, 49, 50, 52, 54, 55, 56, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 74, 75, 76, 79]
    (by decide +kernel) (by decide +kernel)

theorem realizes_082 : Column 82 :=
  ⟨20590, by decide +kernel, class_082⟩

theorem class_083 : ∀ a, a % 2^84 = 7086 → ExactGain a 83 :=
  certify 7086 83 82
    [1, 3, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 27, 30, 33, 34, 35, 38, 39, 41, 42, 45, 47, 49, 51, 52, 54, 55, 56, 57, 61, 63, 64, 65, 66, 69, 70, 72, 77, 78, 81]
    (by decide +kernel) (by decide +kernel)

theorem realizes_083 : Column 83 :=
  ⟨7086, by decide +kernel, class_083⟩

theorem class_084 : ∀ a, a % 2^85 = 8878 → ExactGain a 84 :=
  certify 8878 84 82
    [1, 3, 10, 11, 14, 16, 17, 18, 20, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 37, 39, 40, 41, 46, 51, 53, 56, 60, 64, 66, 67, 68, 71, 73, 74, 75, 76, 80]
    (by decide +kernel) (by decide +kernel)

theorem realizes_084 : Column 84 :=
  ⟨8878, by decide +kernel, class_084⟩

theorem class_085 : ∀ a, a % 2^86 = 15534 → ExactGain a 85 :=
  certify 15534 85 82
    [1, 3, 12, 14, 17, 18, 19, 21, 24, 28, 30, 31, 32, 33, 37, 38, 39, 41, 43, 44, 49, 51, 52, 55, 56, 58, 59, 63, 64, 66, 70, 71, 73, 74, 75, 76, 77, 79]
    (by decide +kernel) (by decide +kernel)

theorem realizes_085 : Column 85 :=
  ⟨15534, by decide +kernel, class_085⟩

theorem band_081 (g : Nat) (lo : 81 ≤ g) (hi : g ≤ 85) : Column g := by
  have hs : g = 81 ∨ g = 82 ∨ g = 83 ∨ g = 84 ∨ g = 85 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_081
  · exact realizes_082
  · exact realizes_083
  · exact realizes_084
  · exact realizes_085

#print axioms band_081
end Gain404
