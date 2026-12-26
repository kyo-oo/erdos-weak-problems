import ObstructionFamilies

/-! Exact extra exponents for Erdős 404 at p = 2.

A list always consists of the actual factorial indices, after the
mandatory start. No finiteness cutoff is assumed in ExactGain.
The search only certifies impossibility. Every successful lower
bound has its own explicit, strictly increasing list of offsets. -/

namespace Gain404

def Above : Nat → List Nat → Prop
  | _, [] => True
  | a, i::B => a < i ∧ Above i B

def value (a : Nat) (B : List Nat) := fact a + (B.map fact).sum

def Reaches (a k : Nat) : Prop :=
  ∃ B, Above a B ∧ 2^(v2 (fact a)+k) ∣ value a B

def ExactGain (a g : Nat) : Prop :=
  Reaches a g ∧ ¬ Reaches a (g+1)

theorem sound_maximum {a g : Nat} (h : ExactGain a g) :
    (∃ B, Above a B ∧ v2 (value a B) = v2 (fact a) + g) ∧
    (∀ B, Above a B → v2 (value a B) ≤ v2 (fact a) + g) := by
  have hp (B : List Nat) : 1 ≤ value a B := Nat.le_trans (fact_pos a) (Nat.le_add_right _ _)
  have upper (B : List Nat) (hb : Above a B) : v2 (value a B) ≤ v2 (fact a)+g := by
    apply Nat.le_of_not_lt
    intro e
    exact h.2 ⟨B,hb,(pow2_dvd_iff _ _ (hp B)).mpr (by omega)⟩
  obtain ⟨B,hb,w⟩ := h.1
  exact ⟨⟨B,hb,Nat.le_antisymm (upper B hb) ((pow2_dvd_iff _ _ (hp B)).mp w)⟩,upper⟩

theorem above_gt {a : Nat} {B : List Nat} (h : Above a B) :
    ∀ i ∈ B, a < i := by
  induction B generalizing a with
  | nil => simp
  | cons b B ih =>
    rw [Above] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact h.1
    exact Nat.lt_trans h.1 (ih h.2 _ hi)

theorem normalize (a k : Nat) (B : List Nat) (hb : Above a B) :
    2^(v2 (fact a)+k) ∣ value a B ↔
    2^k ∣ 1+coinsum a (B.map (fun i => i-a)) := by
  have hp := fact_pos a
  let t := 1 + coinsum a (B.map (fun i => i-a))
  have e : value a B = fact a * t := by
    unfold value t
    rw [sum_fact_eq B a (above_gt hb),Nat.mul_add, Nat.mul_one]
  have ht : 1 ≤ t := Nat.le_add_right _ _
  rw [e,pow2_dvd_iff _ _ (one_le_mul _ _ hp ht), pow2_dvd_iff _ _ ht,
      v2_mul (fact a+t) _ _ (Nat.le_refl _) hp ht]
  omega

theorem transfer (a r M x : Nat) (ha : a % M = r) (J : List Nat) :
    M ∣ x+coinsum a J ↔ M ∣ x+coinsum r J := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.add_mod x,
    coinsum_mod J a M,ha,← Nat.add_mod]

/-- Every remaining coin contains the next product as a factor. -/
theorem remaining (r a j : Nat) (B : List Nat) (hb : Above (a+j) B) :
    pt r (j+1) ∣ coinsum r (B.map (fun i => i-a)) := by
  have e := above_gt hb
  clear hb
  induction B with
  | nil => exact Nat.dvd_zero _
  | cons i B ih =>
    have hi := e i (by simp)
    simp only [List.map_cons,coinsum_cons]
    apply Nat.dvd_add
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i-a by omega)
      rw [hu,pt_split u (j+1) r]
      exact Nat.dvd_mul_right _ _
    · exact ih (fun b h => e b (List.mem_cons_of_mem _ h))

/-- The guard rules out *every* extension at once. Exhausted fuel
cannot be used as a reason to reject a branch. -/
def blocked (M r : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f+1, j, x =>
    let c := pt r (j+1)
    if x % Nat.gcd M c != 0 then true
    else blocked M r f (j+1) x && blocked M r f (j+1) (x+c)

theorem blocked_sound (M r a f j x : Nat) (B : List Nat)
    (hb : Above (a+j) B) (h : blocked M r f j x = true) :
    ¬ M ∣ x+coinsum r (B.map (fun i => i-a)) := by
  induction f generalizing j x B with
  | zero => simp [blocked] at h
  | succ f ih =>
    simp only [blocked] at h
    split at h
    · rename_i he
      intro e
      have d := Nat.dvd_trans (Nat.gcd_dvd_left M (pt r (j+1))) e
      have u := Nat.dvd_trans (Nat.gcd_dvd_right M (pt r (j+1))) (remaining r a j B hb)
      have z := Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_iff_left u).mpr d)
      simp [z] at he
    · obtain ⟨hs,ht⟩ := Bool.and_eq_true _ _ |>.mp h
      cases B with
      | nil => exact ih (j+1) x [] trivial hs
      | cons i B =>
        rw [Above] at hb
        by_cases e : i = a+j+1
        · rw [List.map_cons,coinsum_cons,show i-a=j+1 by omega,← Nat.add_assoc]
          exact ih (j+1) _ B (by rw [show a+(j+1)=i by omega]; exact hb.2) ht
        · exact ih (j+1) _ (i::B) ⟨by omega,hb.2⟩ hs

def increasing : Nat → List Nat → Bool
  | _, [] => true
  | j, i::J => decide (j<i) && increasing i J

theorem translate (a j : Nat) (J : List Nat) (h : increasing j J = true) :
    Above (a+j) (J.map (fun i => a+i)) := by
  induction J generalizing j with
  | nil => trivial
  | cons i J ih =>
    simp [increasing] at h
    exact ⟨Nat.add_lt_add_left h.1 _,ih _ h.2⟩

def witness (r k : Nat) (J : List Nat) : Bool :=
  increasing 0 J && (1+coinsum r J) % (2^k) == 0

theorem realize (a r k : Nat) (J : List Nat) (ha : a % (2^k) = r % (2^k))
    (w : witness r k J = true) : Reaches a k := by
  have h := Bool.and_eq_true _ _ |>.mp w
  have ht := translate a 0 J h.1
  refine ⟨_,ht,(normalize _ _ _ ht).mpr ?_⟩
  simp [Function.comp_def]
  rw [transfer a _ _ _ ha, ← transfer r _ _ _ rfl]
  exact Nat.dvd_of_mod_eq_zero (eq_of_beq h.2)

theorem certify (r k f : Nat) (J : List Nat)
    (w : witness r k J = true) (u : blocked (2^(k+1)) r f 0 1 = true)
    (a : Nat) (ha : a % (2^(k+1)) = r) : ExactGain a k := by
  have l : a % (2^k) = r % (2^k) := by
    rw [← ha, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ k))]
  refine ⟨realize a r k J l w, ?_⟩
  rintro ⟨B,hb,h⟩
  exact blocked_sound _ _ a f 0 1 B hb u ((transfer a r _ 1 ha _).mp ((normalize _ _ _ hb).mp h))

#print axioms certify
#print axioms sound_maximum

end Gain404

namespace Gain404

/-- Each branch asserts the optimum on a whole residue class. -/
def Column (g : Nat) : Prop :=
  ∃ r, r < 2^(g+1) ∧ ∀ a, a % 2^(g+1) = r → ExactGain a g

theorem column_unbounded {g : Nat} (h : Column g) (n : Nat) :
    ∃ a, n < a ∧ ExactGain a g := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r+2^(g+1)*(n+1),?_,h _ ?_⟩
  · have hp : 0 < 2^(g+1) := Nat.pow_pos (by decide)
    have he := Nat.mul_le_mul_right (n+1) hp
    rw [Nat.one_mul] at he
    omega
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

theorem lower_closed {a g k : Nat} (h : Reaches a g) (e : k ≤ g) : Reaches a k := by
  obtain ⟨B,hb,d⟩ := h
  exact ⟨B,hb,Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.add_le_add_left e _)) d⟩

theorem unique_gain {a u v : Nat} (h : ExactGain a u) (f : ExactGain a v) : u = v := by
  rcases Nat.lt_trichotomy u v with hu|he|hv
  · exact False.elim (h.2 (lower_closed f.1 hu))
  · exact he
  · exact False.elim (f.2 (lower_closed h.1 hv))

theorem odd_zero (a : Nat) (ha : a%2=1) : ExactGain a 0 :=
  certify 1 0 1 [] (by decide +kernel) (by decide +kernel) a ha

theorem four_three (a : Nat) (ha : a%8=4) : ExactGain a 3 := by
  have u := Nat.mod_mod_of_dvd a (show 8 ∣ 16 by decide)
  have v := Nat.mod_lt a (by decide : 0<16)
  rcases show a%16=4 ∨ a%16=12 by omega with e|e
  · exact certify 4 3 4 [1,3] (by decide +kernel) (by decide +kernel) a e
  · exact certify 12 3 4 [1,3] (by decide +kernel) (by decide +kernel) a e

/-- Three sparse corrections of the cube witness, plus a fourth
choice, cover the remaining zero-mod-eight starts. -/
def sixMask (r : Nat) : List Nat :=
  if r%4 = 2 then [1,3]
  else if r%32 = 0 then [1,3,5]
  else if r%32 = 8 then [1,3,4,6]
  else if r%32 = 16 then [1,3,4]
  else [1,3,4,7]

def sixOK (r : Nat) : Bool :=
  r%2 == 1 || r%8 == 4 || witness r 6 (sixMask r)

theorem six_coverage : (List.range 64).all sixOK = true := by decide +kernel

theorem small_cases (a : Nat) :
    ExactGain a 0 ∨ ExactGain a 3 ∨ Reaches a 6 := by
  have hr := Nat.mod_lt a (by decide : 0<64)
  have h := List.all_eq_true.mp six_coverage (a%64) (List.mem_range.mpr hr)
  simp only [sixOK,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with (u|v)|w
  · left; exact odd_zero a (by omega)
  · right; left; exact four_three a (by omega)
  · right; right; exact realize a (a%64) 6 _ (by change a%64=(a%64)%64; omega) w

theorem gap_exclusion {a g : Nat} (h : ExactGain a g) : g=0 ∨ g=3 ∨ 6 ≤ g := by
  rcases small_cases a with u|v|w
  · exact Or.inl (unique_gain h u)
  · exact Or.inr (Or.inl (unique_gain h v))
  · by_cases he : g < 6
    · exact False.elim (h.2 (lower_closed w he))
    · omega

theorem column_zero : Column 0 := ⟨1,by decide,odd_zero⟩
theorem column_three : Column 3 :=
  ⟨4,by decide,certify 4 3 4 [1,3] (by decide +kernel) (by decide +kernel)⟩

/-- A certificate for one start gives a certificate on its full
progression. No dependence on the length of the candidate list remains. -/
theorem progression {g r : Nat} (hr : r < 2^(g+1))
    (h : ∀ a, a % 2^(g+1) = r → ExactGain a g) (t : Nat) :
    ExactGain (r+2^(g+1)*t) g := by
  apply h
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

#print axioms gap_exclusion
#print axioms column_unbounded
end Gain404
