import GainKernel

/-! Exact extra exponents 66 through 70. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_066 : ∀ a, a % 2^67 = 147573952589676411566 → ExactGain a 66 :=
  certify 147573952589676411566 66 66
    [1, 3, 10, 11, 14, 16, 17, 21, 26, 27, 28, 30, 31, 33, 34, 36, 40, 42, 45, 47, 48, 49, 50, 53, 55, 57, 58, 61, 62, 63, 64]
    (by decide +kernel) (by decide +kernel)

theorem realizes_066 : Column 66 :=
  ⟨147573952589676411566, by decide +kernel, class_066⟩

theorem class_067 : ∀ a, a % 2^68 = 25198 → ExactGain a 67 :=
  certify 25198 67 66
    [1, 2, 4, 5, 7, 9, 10, 11, 13, 15, 16, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 39, 41, 46, 47, 49, 51, 52, 55, 56, 58, 60, 65]
    (by decide +kernel) (by decide +kernel)

theorem realizes_067 : Column 67 :=
  ⟨25198, by decide +kernel, class_067⟩

theorem class_068 : ∀ a, a % 2^69 = 590295810358705647922 → ExactGain a 68 :=
  certify 590295810358705647922 68 70
    [1, 3, 7, 8, 10, 12, 15, 17, 21, 22, 28, 30, 31, 32, 33, 38, 39, 40, 44, 48, 50, 52, 54, 56, 57, 58, 59, 60, 62, 64, 66, 67, 68]
    (by decide +kernel) (by decide +kernel)

theorem realizes_068 : Column 68 :=
  ⟨590295810358705647922, by decide +kernel, class_068⟩

theorem class_069 : ∀ a, a % 2^70 = 2882 → ExactGain a 69 :=
  certify 2882 69 70
    [1, 3, 4, 5, 9, 12, 14, 15, 16, 19, 20, 21, 22, 24, 25, 27, 28, 30, 32, 36, 38, 39, 41, 42, 43, 45, 46, 47, 49, 50, 51, 54, 56, 59, 60, 61, 62, 63, 64, 66, 69]
    (by decide +kernel) (by decide +kernel)

theorem realizes_069 : Column 69 :=
  ⟨2882, by decide +kernel, class_069⟩

theorem class_070 : ∀ a, a % 2^71 = 11328 → ExactGain a 70 :=
  certify 11328 70 72
    [1, 3, 5, 12, 13, 15, 18, 19, 21, 23, 24, 28, 30, 31, 35, 36, 38, 39, 40, 41, 42, 44, 45, 46, 53, 58, 59, 62, 64, 65, 66, 68]
    (by decide +kernel) (by decide +kernel)

theorem realizes_070 : Column 70 :=
  ⟨11328, by decide +kernel, class_070⟩

theorem band_066 (g : Nat) (lo : 66 ≤ g) (hi : g ≤ 70) : Column g := by
  have hs : g = 66 ∨ g = 67 ∨ g = 68 ∨ g = 69 ∨ g = 70 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_066
  · exact realizes_067
  · exact realizes_068
  · exact realizes_069
  · exact realizes_070

#print axioms band_066
end Gain404
