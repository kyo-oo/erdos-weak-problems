import GainKernel

/-! Exact extra exponents 76 through 80. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_076 : ∀ a, a % 2^77 = 17936 → ExactGain a 76 :=
  certify 17936 76 80
    [1, 3, 4, 6, 7, 8, 11, 14, 19, 21, 23, 25, 26, 28, 30, 31, 32, 36, 38, 41, 43, 47, 53, 55, 56, 57, 59, 60, 61, 62, 64, 65, 66, 67, 71, 72, 73, 74, 76, 77, 78]
    (by decide +kernel) (by decide +kernel)

theorem realizes_076 : Column 76 :=
  ⟨17936, by decide +kernel, class_076⟩

theorem class_077 : ∀ a, a % 2^78 = 4946 → ExactGain a 77 :=
  certify 4946 77 78
    [1, 3, 4, 5, 12, 16, 19, 20, 21, 24, 25, 26, 28, 29, 31, 33, 35, 36, 37, 38, 40, 44, 45, 49, 50, 51, 53, 54, 55, 58, 59, 63, 64, 66, 68, 70, 73]
    (by decide +kernel) (by decide +kernel)

theorem realizes_077 : Column 77 :=
  ⟨4946, by decide +kernel, class_077⟩

theorem class_078 : ∀ a, a % 2^79 = 604462909807314587349016 → ExactGain a 78 :=
  certify 604462909807314587349016 78 80
    [1, 3, 4, 7, 9, 10, 12, 14, 16, 19, 20, 23, 24, 25, 26, 31, 34, 36, 37, 40, 41, 42, 47, 50, 55, 57, 58, 59, 60, 62, 63, 64, 65, 67, 68, 69, 71, 75, 76, 79]
    (by decide +kernel) (by decide +kernel)

theorem realizes_078 : Column 78 :=
  ⟨604462909807314587349016, by decide +kernel, class_078⟩

theorem class_079 : ∀ a, a % 2^80 = 1208925819614629174702642 → ExactGain a 79 :=
  certify 1208925819614629174702642 79 78
    [1, 3, 4, 5, 6, 7, 8, 13, 19, 24, 25, 26, 27, 28, 33, 36, 38, 39, 40, 42, 44, 45, 50, 52, 55, 56, 62, 64, 67, 71]
    (by decide +kernel) (by decide +kernel)

theorem realizes_079 : Column 79 :=
  ⟨1208925819614629174702642, by decide +kernel, class_079⟩

theorem class_080 : ∀ a, a % 2^81 = 2417851639229258349409920 → ExactGain a 80 :=
  certify 2417851639229258349409920 80 84
    [1, 3, 5, 8, 10, 14, 18, 23, 29, 30, 34, 39, 40, 41, 42, 43, 44, 45, 46, 48, 51, 52, 53, 55, 56, 60, 61, 62, 63, 64, 67, 68, 70, 71, 73, 75, 76, 77, 79, 80]
    (by decide +kernel) (by decide +kernel)

theorem realizes_080 : Column 80 :=
  ⟨2417851639229258349409920, by decide +kernel, class_080⟩

theorem band_076 (g : Nat) (lo : 76 ≤ g) (hi : g ≤ 80) : Column g := by
  have hs : g = 76 ∨ g = 77 ∨ g = 78 ∨ g = 79 ∨ g = 80 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_076
  · exact realizes_077
  · exact realizes_078
  · exact realizes_079
  · exact realizes_080

#print axioms band_076
end Gain404
