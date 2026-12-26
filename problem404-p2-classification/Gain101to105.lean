import GainKernel

/-! Exact extra exponents 101 through 105. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_101 : ∀ a, a % 2^102 = 12702 → ExactGain a 101 :=
  certify 12702 101 98
    [1, 3, 4, 5, 7, 10, 16, 18, 19, 20, 22, 24, 28, 30, 33, 37, 41, 42, 43, 46, 47, 49, 52, 56, 57, 58, 59, 61, 63, 64, 68, 72, 78, 79, 80, 82, 83, 85, 86, 89, 90, 93, 95, 96]
    (by decide +kernel) (by decide +kernel)

theorem realizes_101 : Column 101 :=
  ⟨12702, by decide +kernel, class_101⟩

theorem class_102 : ∀ a, a % 2^103 = 21918 → ExactGain a 102 :=
  certify 21918 102 98
    [1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 22, 23, 24, 25, 30, 31, 33, 35, 36, 39, 41, 43, 46, 47, 49, 50, 52, 53, 57, 58, 63, 65, 71, 72, 73, 75, 77, 78, 83, 86, 88, 90, 91, 92, 93]
    (by decide +kernel) (by decide +kernel)

theorem realizes_102 : Column 102 :=
  ⟨21918, by decide +kernel, class_102⟩

theorem class_103 : ∀ a, a % 2^104 = 8472 → ExactGain a 103 :=
  certify 8472 103 104
    [1, 3, 4, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 20, 21, 23, 29, 31, 36, 37, 38, 40, 47, 48, 49, 51, 52, 53, 56, 57, 58, 60, 62, 63, 69, 75, 77, 78, 79, 80, 81, 83, 84, 86, 88, 89, 90, 91, 92, 93, 96, 99, 102]
    (by decide +kernel) (by decide +kernel)

theorem realizes_103 : Column 103 :=
  ⟨8472, by decide +kernel, class_103⟩

theorem class_104 : ∀ a, a % 2^105 = 7744 → ExactGain a 104 :=
  certify 7744 104 108
    [1, 3, 5, 13, 15, 16, 17, 20, 24, 28, 31, 33, 35, 38, 46, 51, 53, 54, 56, 58, 59, 62, 65, 66, 67, 68, 70, 74, 75, 76, 83, 84, 85, 87, 88, 89, 94, 98, 99, 103, 104]
    (by decide +kernel) (by decide +kernel)

theorem realizes_104 : Column 104 :=
  ⟨7744, by decide +kernel, class_104⟩

theorem class_105 : ∀ a, a % 2^106 = 5910 → ExactGain a 105 :=
  certify 5910 105 106
    [1, 2, 6, 9, 15, 16, 18, 24, 26, 29, 31, 32, 33, 34, 38, 41, 46, 47, 48, 51, 54, 56, 60, 61, 62, 63, 64, 65, 68, 69, 71, 74, 75, 76, 79, 80, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 101, 105]
    (by decide +kernel) (by decide +kernel)

theorem realizes_105 : Column 105 :=
  ⟨5910, by decide +kernel, class_105⟩

theorem band_101 (g : Nat) (lo : 101 ≤ g) (hi : g ≤ 105) : Column g := by
  have hs : g = 101 ∨ g = 102 ∨ g = 103 ∨ g = 104 ∨ g = 105 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_101
  · exact realizes_102
  · exact realizes_103
  · exact realizes_104
  · exact realizes_105

#print axioms band_101
end Gain404
