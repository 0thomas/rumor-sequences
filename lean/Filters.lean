import Translation

/- Correctness of the arithmetic filters. The large searches use C++. -/
namespace Rumor.Filters
open OMA.S_oeis_a177356 Rumor.Boundary Rumor.Translate
variable {b n z i j r k x h : Nat}

theorem absorb (hz : rumorSeq b n z i = 0) (j : Nat) :
    rumorSeq b n z (i+j)=0 := by
  rw [split_walk,hz,zero_seed]

theorem residue (b n z h : Nat) :
    rumorSeq b n (z%(n+1)) (h+1) = rumorSeq b n z (h+1) := by
  induction h with
  | zero =>
    simp only [rumorSeq,show 0+1+n=n+1 by omega,Nat.mul_mod_mod]
  | succ h ih =>
    rw [rumorSeq,ih]
    rfl

/-- At each step y is the distance from the top of the row.
The identity is used only up to the first zero. -/
theorem complementary (hx : x ≤ n) :
    let a := b*x%(n+1)
    let c := b*(n-x+1)%(n+1)
    (a=0 ∧ c=0) ∨ (0<a ∧ 0<c ∧ a+c=n+1) := by
  dsimp only
  have ha := Nat.mod_lt (b*x) (show 0<n+1 by omega)
  have hc := Nat.mod_lt (b*(n-x+1)) (show 0<n+1 by omega)
  have hh : (b*x%(n+1)+b*(n-x+1)%(n+1))%(n+1) = 0 := by
    rw [Nat.mod_add_mod,Nat.add_mod_mod,← Nat.mul_add,
        show x+(n-x+1)=n+1 by omega,Nat.mul_mod_left]
  by_cases hu : b*x%(n+1)+b*(n-x+1)%(n+1)<n+1
  · rw [Nat.mod_eq_of_lt hu] at hh
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hu),Nat.mod_eq_of_lt (by omega)] at hh
    omega

/-- All unrestricted binary digit costs at fixed starting row n. -/
inductive Cost (n : Nat) : Nat → Nat → Prop
 | nil : Cost n 0 0
 | next {h w : Nat} (old : Cost n h w) (d : Nat) (bit : d≤1) :
     Cost n (h+1) (2*w+(n+h+1)*d)

theorem unroll (hz : z≤n) (h : Nat) :
    ∃ w, Cost n h w ∧ rumorSeq 2 n z h + w = 2^h*z := by
  induction h with
  | zero =>
    refine ⟨0,.nil,?_⟩
    simp [rumorSeq]
  | succ h ih =>
    obtain ⟨w,hw,he⟩ := ih
    let x := rumorSeq 2 n z h
    have hu : x < n+h+1 := by
      unfold x
      cases h with
      | zero => simp [rumorSeq]; omega
      | succ k =>
        have := path (b:=2) (n:=n) (z:=z) (h:=k+1) (Or.inr (by omega))
        omega
    let d := 2*x/(n+h+1)
    have hd : d<2 := (Nat.div_lt_iff_lt_mul (by omega : 0<n+h+1)).mpr (by omega)
    refine ⟨_,.next hw d (by omega),?_⟩
    rw [rumorSeq,show h+1+n=n+h+1 by omega,Nat.pow_succ',Nat.mul_assoc]
    have := Nat.mod_add_div (2*x) (n+h+1)
    unfold d x at *
    omega

theorem filtered (hz : z≤n) (h : Nat) :
    ∃ w, Cost n h w ∧ (rumorSeq 2 n z h+w)%2^h=0 := by
  obtain ⟨w,hw,he⟩ := unroll hz h
  exact ⟨w,hw,he ▸ Nat.mul_mod_right _ _⟩

/-- Two steps on the half-state of an even row. -/
theorem half (k x : Nat) :
    rumorSeq 2 (2*k) (2*x) 2 = 2 * ((4*x%(2*k+1))%(k+1)) := by
  rw [rumorSeq,rumorSeq,rumorSeq,show 0+1+2*k=2*k+1 by omega,
      show 1+1+2*k=2*(k+1) by omega,show 2*(2*x)=4*x by omega,Nat.mul_mod_mul_left]

/-- Branch formula on the full state. -/
def reducePair (r x : Nat) :=
  if 3*r+4 ≤ 4*x then 4*x-(3*r+4)
  else if 2*r+2 ≤ 4*x then 4*x-(2*r+2)
  else if r+2 ≤ 4*x then 4*x-(r+2)
  else 4*x

theorem pair (hx : x < r) : rumorSeq 2 r x 2 = reducePair r x := by
  have simple : ∀ a m : Nat, a<2*m →
      a%m=if m≤a then a-m else a := by
    intro a m ha
    split
    · rw [Nat.mod_eq_sub_mod (by omega : m≤a),Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [rumorSeq,rumorSeq,rumorSeq,show 0+1+r=r+1 by omega,show 1+1+r=r+2 by omega,
    simple _ _ (by have := Nat.mod_lt (2*x) (show 0<r+1 by omega); omega),
    simple _ _ (by omega)]
  unfold reducePair
  repeat' first | split | omega
end Rumor.Filters
#print axioms Rumor.Filters.absorb
#print axioms Rumor.Filters.residue
#print axioms Rumor.Filters.complementary
#print axioms Rumor.Filters.filtered
#print axioms Rumor.Filters.half
#print axioms Rumor.Filters.pair
