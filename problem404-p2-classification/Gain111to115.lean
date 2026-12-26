import GainKernel

/-! Exact extra exponents 111 through 115. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_111 : ∀ a, a % 2^112 = 21328 → ExactGain a 111 :=
  certify 21328 111 112
    [1, 3, 4, 6, 7, 10, 11, 12, 13, 15, 18, 19, 23, 25, 27, 31, 32, 33, 37, 39, 42, 44, 46, 48, 49, 50, 52, 53, 54, 63, 65, 66, 68, 71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 85, 88, 91, 96, 101, 103, 104, 105, 106, 107, 108]
    (by decide +kernel) (by decide +kernel)

theorem realizes_111 : Column 111 :=
  ⟨21328, by decide +kernel, class_111⟩

theorem class_112 : ∀ a, a % 2^113 = 42128 → ExactGain a 112 :=
  certify 42128 112 112
    [1, 3, 4, 6, 7, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 33, 35, 36, 38, 41, 42, 46, 48, 49, 50, 53, 54, 56, 57, 62, 63, 64, 71, 74, 75, 76, 77, 78, 81, 82, 84, 85, 87, 91, 92, 93, 95, 96, 98, 102, 106, 107, 111]
    (by decide +kernel) (by decide +kernel)

theorem realizes_112 : Column 112 :=
  ⟨42128, by decide +kernel, class_112⟩

theorem class_113 : ∀ a, a % 2^114 = 12582 → ExactGain a 113 :=
  certify 12582 113 114
    [1, 2, 4, 5, 8, 10, 13, 15, 16, 19, 20, 21, 24, 27, 29, 33, 34, 36, 38, 42, 43, 44, 46, 47, 50, 51, 52, 53, 54, 55, 56, 60, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 78, 79, 81, 88, 93, 94, 95, 96, 97, 101, 102, 103, 104, 106, 108, 110]
    (by decide +kernel) (by decide +kernel)

theorem realizes_113 : Column 113 :=
  ⟨12582, by decide +kernel, class_113⟩

theorem class_114 : ∀ a, a % 2^115 = 16386 → ExactGain a 114 :=
  certify 16386 114 118
    [1, 3, 4, 5, 9, 10, 13, 14, 17, 18, 19, 21, 22, 25, 26, 30, 32, 33, 38, 39, 40, 42, 43, 44, 48, 49, 52, 54, 55, 56, 57, 58, 59, 60, 63, 66, 67, 68, 70, 71, 74, 75, 79, 82, 84, 85, 87, 88, 89, 90, 92, 97, 99, 105, 108, 109, 110, 111, 112, 114, 115, 116]
    (by decide +kernel) (by decide +kernel)

theorem realizes_114 : Column 114 :=
  ⟨16386, by decide +kernel, class_114⟩

theorem class_115 : ∀ a, a % 2^116 = 32846 → ExactGain a 115 :=
  certify 32846 115 114
    [1, 3, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 28, 29, 32, 33, 35, 36, 39, 41, 43, 45, 47, 48, 50, 51, 52, 53, 54, 57, 60, 61, 63, 65, 70, 71, 76, 82, 84, 87, 90, 91, 92, 97, 99, 100, 102, 104, 106, 107, 108, 109, 110, 111, 112]
    (by decide +kernel) (by decide +kernel)

theorem realizes_115 : Column 115 :=
  ⟨32846, by decide +kernel, class_115⟩

theorem band_111 (g : Nat) (lo : 111 ≤ g) (hi : g ≤ 115) : Column g := by
  have hs : g = 111 ∨ g = 112 ∨ g = 113 ∨ g = 114 ∨ g = 115 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_111
  · exact realizes_112
  · exact realizes_113
  · exact realizes_114
  · exact realizes_115

#print axioms band_111
end Gain404
