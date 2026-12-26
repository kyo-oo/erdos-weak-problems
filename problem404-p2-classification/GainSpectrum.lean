import Gain006to010
import Gain011to015
import Gain016to020
import Gain021to025
import Gain026to030
import Gain031to035
import Gain036to040
import Gain041to045
import Gain046to050
import Gain051to055
import Gain056to060
import Gain061to065
import Gain066to070
import Gain071to075
import Gain076to080
import Gain081to085
import Gain086to090
import Gain091to095
import Gain096to100
import Gain101to105

/-! The finite initial spectrum for Erdős 404 at 2.
The parameter bounded by 105 is the extra exponent. The starting
integer and the indices in the sums are unbounded. -/
namespace Gain404

set_option maxHeartbeats 4000000

theorem filled (g : Nat) (lo : 6 ≤ g) (hi : g ≤ 105) : Column g := by
  by_cases h6 : g ≤ 10
  · exact band_006 g (by omega) h6
  by_cases h11 : g ≤ 15
  · exact band_011 g (by omega) h11
  by_cases h16 : g ≤ 20
  · exact band_016 g (by omega) h16
  by_cases h21 : g ≤ 25
  · exact band_021 g (by omega) h21
  by_cases h26 : g ≤ 30
  · exact band_026 g (by omega) h26
  by_cases h31 : g ≤ 35
  · exact band_031 g (by omega) h31
  by_cases h36 : g ≤ 40
  · exact band_036 g (by omega) h36
  by_cases h41 : g ≤ 45
  · exact band_041 g (by omega) h41
  by_cases h46 : g ≤ 50
  · exact band_046 g (by omega) h46
  by_cases h51 : g ≤ 55
  · exact band_051 g (by omega) h51
  by_cases h56 : g ≤ 60
  · exact band_056 g (by omega) h56
  by_cases h61 : g ≤ 65
  · exact band_061 g (by omega) h61
  by_cases h66 : g ≤ 70
  · exact band_066 g (by omega) h66
  by_cases h71 : g ≤ 75
  · exact band_071 g (by omega) h71
  by_cases h76 : g ≤ 80
  · exact band_076 g (by omega) h76
  by_cases h81 : g ≤ 85
  · exact band_081 g (by omega) h81
  by_cases h86 : g ≤ 90
  · exact band_086 g (by omega) h86
  by_cases h91 : g ≤ 95
  · exact band_091 g (by omega) h91
  by_cases h96 : g ≤ 100
  · exact band_096 g (by omega) h96
  exact band_101 g (by omega) hi

/-- Complete spectrum through 105, with a whole arithmetic progression
for each admissible gain. No restriction on candidate factorial indices. -/
theorem spectrum (g : Nat) (h : g ≤ 105) :
    Column g ↔ g=0 ∨ g=3 ∨ 6 ≤ g := by
  constructor
  · intro u
    obtain ⟨_,_,e⟩ := column_unbounded u 0
    exact gap_exclusion e
  · rintro (rfl|rfl|l)
    · exact column_zero
    · exact column_three
    · exact filled g l h

theorem attained_iff (g : Nat) (h : g ≤ 105) :
    (∃ a, 0 < a ∧ ExactGain a g) ↔ g=0 ∨ g=3 ∨ 6 ≤ g := by
  constructor
  · rintro ⟨a,_,e⟩
    exact gap_exclusion e
  · intro e
    exact column_unbounded ((spectrum g h).mpr e) 0

private theorem next_residue (n M r : Nat) (hr : r < M) :
    ∃ t, n < r+M*t ∧ r+M*t ≤ n+M := by
  have hp : 0 < M := by omega
  have hm := Nat.mod_lt n hp
  have hn := Nat.mod_add_div n M
  by_cases he : n%M < r
  · exact ⟨n/M, by omega,by omega⟩
  · refine ⟨n/M+1,?_,?_⟩ <;> rw [Nat.mul_add,Nat.mul_one] <;> omega

/-- The next occurrence is never more than one period away. -/
theorem interval_hit {g : Nat} (col : Column g) (n : Nat) :
    ∃ a, n < a ∧ a ≤ n+2^(g+1) ∧ ExactGain a g := by
  obtain ⟨r,hr,h⟩ := col
  obtain ⟨t,h1,h2⟩ := next_residue n _ r hr
  exact ⟨_,h1,h2,progression hr h t⟩

/-- Direct maximum statement in factorials. For every starting threshold
n this gives a later positive a, an attaining list, and an upper bound
for every possible increasing list with the same first factorial. -/
theorem factorial_spectrum (g : Nat) (hg : g ≤ 105)
    (ok : g=0 ∨ g=3 ∨ 6 ≤ g) (n : Nat) :
    ∃ a, n < a ∧ a ≤ n+2^(g+1) ∧
      (∃ B, Above a B ∧ v2 (fact a + (B.map fact).sum) = v2 (fact a) + g) ∧
      (∀ B, Above a B → v2 (fact a + (B.map fact).sum) ≤ v2 (fact a) + g) := by
  obtain ⟨a,ha,hu,h⟩ := interval_hit ((spectrum g hg).mpr ok) n
  exact ⟨a,ha,hu,sound_maximum h⟩

#print axioms attained_iff
#print axioms factorial_spectrum
end Gain404
