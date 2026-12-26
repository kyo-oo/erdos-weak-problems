import GainKernel

/-! Exact extra exponents 106 through 110. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_106 : ∀ a, a % 2^107 = 14382 → ExactGain a 106 :=
  certify 14382 106 106
    [1, 3, 8, 9, 11, 12, 14, 17, 20, 22, 23, 25, 28, 31, 34, 35, 36, 38, 39, 40, 42, 44, 45, 48, 49, 51, 52, 53, 54, 56, 62, 63, 65, 66, 67, 68, 70, 73, 81, 82, 84, 85, 89, 90, 93, 94, 95, 96, 97, 101, 103]
    (by decide +kernel) (by decide +kernel)

theorem realizes_106 : Column 106 :=
  ⟨14382, by decide +kernel, class_106⟩

theorem class_107 : ∀ a, a % 2^108 = 46998 → ExactGain a 107 :=
  certify 46998 107 106
    [1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 14, 17, 22, 24, 32, 33, 34, 37, 38, 39, 40, 44, 48, 50, 51, 54, 57, 58, 59, 61, 62, 63, 65, 69, 70, 71, 72, 74, 76, 77, 83, 84, 86, 87, 89, 92, 95, 97, 100, 101, 104]
    (by decide +kernel) (by decide +kernel)

theorem realizes_107 : Column 107 :=
  ⟨46998, by decide +kernel, class_107⟩

theorem class_108 : ∀ a, a % 2^109 = 45842 → ExactGain a 108 :=
  certify 45842 108 110
    [1, 3, 7, 9, 10, 13, 14, 16, 18, 19, 21, 23, 26, 27, 29, 30, 35, 37, 38, 40, 41, 42, 43, 45, 46, 49, 50, 52, 57, 60, 66, 67, 68, 70, 73, 76, 77, 78, 80, 82, 83, 84, 85, 87, 88, 90, 93, 94, 96, 99, 101, 102, 104, 105, 106]
    (by decide +kernel) (by decide +kernel)

theorem realizes_108 : Column 108 :=
  ⟨45842, by decide +kernel, class_108⟩

theorem class_109 : ∀ a, a % 2^110 = 16448 → ExactGain a 109 :=
  certify 16448 109 112
    [1, 3, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 31, 32, 34, 35, 36, 38, 40, 41, 43, 44, 48, 50, 53, 57, 58, 60, 62, 63, 65, 67, 69, 70, 71, 75, 78, 81, 82, 85, 87, 88, 89, 93, 95, 99, 100, 101, 102, 104, 106, 110]
    (by decide +kernel) (by decide +kernel)

theorem realizes_109 : Column 109 :=
  ⟨16448, by decide +kernel, class_109⟩

theorem class_110 : ∀ a, a % 2^111 = 43746 → ExactGain a 110 :=
  certify 43746 110 110
    [1, 3, 6, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 25, 26, 30, 31, 32, 36, 39, 40, 41, 46, 47, 49, 50, 51, 52, 53, 55, 57, 58, 61, 62, 63, 66, 69, 70, 72, 75, 76, 83, 84, 85, 86, 90, 94, 95, 96, 99, 100, 101, 102, 105, 109]
    (by decide +kernel) (by decide +kernel)

theorem realizes_110 : Column 110 :=
  ⟨43746, by decide +kernel, class_110⟩

theorem band_106 (g : Nat) (lo : 106 ≤ g) (hi : g ≤ 110) : Column g := by
  have hs : g = 106 ∨ g = 107 ∨ g = 108 ∨ g = 109 ∨ g = 110 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_106
  · exact realizes_107
  · exact realizes_108
  · exact realizes_109
  · exact realizes_110

#print axioms band_106
end Gain404
