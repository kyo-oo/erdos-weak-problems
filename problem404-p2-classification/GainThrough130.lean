import GainSpectrum
import GainDecision
import Gain106to110
import Gain111to115
import Gain116to120
import Gain121to125
import Gain126to130

/-! Complete initial spectrum through 130 with no restriction on starts. -/
namespace Gain404

theorem columns_through_130 (g : Nat) (hg : g ≤ 130) :
    Column g ↔ g=0 ∨ g=3 ∨ 6 ≤ g := by
  by_cases h : g ≤ 105
  · exact spectrum g h
  constructor
  · intro _; omega
  · intro _
    by_cases a : g ≤ 110
    · exact band_106 _ (by omega) a
    by_cases b : g ≤ 115
    · exact band_111 _ (by omega) b
    by_cases c : g ≤ 120
    · exact band_116 _ (by omega) c
    by_cases d : g ≤ 125
    · exact band_121 _ (by omega) d
    exact band_126 _ (by omega) hg

theorem positive_spectrum (g : Nat) (hg : g ≤ 130) :
    (∃ a, 0 < a ∧ ExactGain a g) ↔ g=0 ∨ g=3 ∨ 6 ≤ g :=
  (column_iff_exists g).symm.trans (columns_through_130 g hg)

/-- Every admissible extra exponent occurs in every interval of
length 2^(g+1). The maximum is proved on arbitrary factorial lists. -/
theorem factorial_spectrum_130 (g : Nat) (hg : g ≤ 130) (n : Nat) :
    (∃ a, n < a ∧ a ≤ n+2^(g+1) ∧
      (∃ B, Above a B ∧ v2 (fact a + (B.map fact).sum) = v2 (fact a) + g) ∧
      (∀ B, Above a B → v2 (fact a + (B.map fact).sum) ≤ v2 (fact a) + g)) ↔
    g=0 ∨ g=3 ∨ 6 ≤ g := by
  constructor
  · rintro ⟨a,ha,_,⟨B,hb,h⟩,up⟩
    have pos (L : List Nat) : 1 ≤ value a L :=
      Nat.le_trans (fact_pos a) (Nat.le_add_right _ _)
    apply gap_exclusion (a:=a)
    constructor
    · exact ⟨B,hb,(pow2_dvd_iff _ _ (pos B)).mpr (Nat.le_of_eq h.symm)⟩
    · rintro ⟨L,hl,d⟩
      have high := (pow2_dvd_iff _ _ (pos L)).mp d
      have low := up L hl
      unfold value at high
      omega
  · intro ok
    obtain ⟨a,ha,hu,h⟩ := interval_hit ((columns_through_130 g hg).mpr ok) n
    exact ⟨a,ha,hu,sound_maximum h⟩

#print axioms positive_spectrum
#print axioms factorial_spectrum_130
end Gain404
