import Prime
import Filters

/-!
Logical interface of the interval checker. An interval is certified by an
upper test for each relevant base and one positive state just before its
proposed last row. These are inputs to the theorem. The large C++ runs
establish them computationally outside Lean.
-/
namespace Rumor.Intervals
open OMA.S_oeis_a177356 Rumor.Translate Rumor.Cuts Rumor.Filters
variable {b n N H T a s q k : Nat}

/-- The recurrence for arbitrary signed initial seeds. -/
def signedWalk (b n : Nat) (z : Int) : Nat → Int
  | 0 => z
  | i+1 => (b * signedWalk b n z i) % ((i+1+n : Nat) : Int)

theorem signed_nat (b n z i : Nat) :
    signedWalk b n z i = (rumorSeq b n z i : Int) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [signedWalk,rumorSeq,ih,Int.natCast_emod,Int.natCast_mul]

theorem signed_reduce (b n : Nat) (z : Int) (i : Nat) :
    signedWalk b n z (i+1) =
    (rumorSeq b n (z % ((n+1 : Nat) : Int)).toNat (i+1) : Int) := by
  induction i with
  | zero =>
    rw [signedWalk,signedWalk,rumorSeq,rumorSeq,show 0+1+n=n+1 by omega,
      Int.natCast_emod,Int.natCast_mul,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    rw [Int.mul_emod,Int.mul_emod (b : Int) (z % _),Int.emod_emod]
  | succ i ih => rw [signedWalk,rumorSeq,ih,Int.natCast_emod,Int.natCast_mul]

/-- At each base either check all launch residues, or cover them using a
later multiple. A previously verified test at a larger prefix also suffices. -/
def Test (b H T : Nat) : Prop :=
  (∀ z ≤ H, rumorSeq b H z (T-H) = 0) ∨
    (∃ s q, H<s ∧ s≤T ∧ s=b*q ∧ ∀ x<q, rumorSeq b s (b*x) (T-s) = 0)

theorem sufficient (hn : n≤H) (ht : H<T) (test : Test b H T) (z : Nat) :
    rumorSeq b n z (T-n) = 0 := by
  rcases test with hz | ⟨s,q,hs,hst,he,hc⟩
  · rw [show T-n=(H-n)+(T-H) by omega, split_walk, show n+(H-n)=H by omega]
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show T-H ≠ 0 by omega)
    change T-H=i+1 at hi
    rw [hi,← residue]
    rw [← hi]
    exact hz _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))
  · have hh := cover (n:=n) (by omega : n<s) he hc z
    rwa [show s-n+(T-s)=T-n by omega] at hh

theorem reuse (hn : n≤H) (ht : H<T) (ht' : T≤s) (e : Test b H T) :
    Test b n s := by
  left
  intro z _
  have hx := absorb (sufficient hn ht e z) (s-T)
  rwa [show T-n+(s-T)=s-n by omega] at hx

/-- The proposed deadline is on or after each launch, with zero state. -/
def Covers (N c : Nat) : Prop :=
  ∀ b : Nat, 1<b → ∀ n : Nat, 1≤n → n≤N → n≤max b c ∧ ∀ z : Int,
    signedWalk b n z (max b c - n) = 0

theorem upper (hn : N≤H) (ht : H<T)
    (checks : ∀ b, 1<b → b≤H → Test b H T) : Covers N T := by
  intro b hb n _ hle
  refine ⟨by omega,?_⟩
  intro z
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show max b T-n≠0 by omega)
  change max b T-n=i+1 at hi
  rw [hi,signed_reduce,Int.natCast_eq_zero,← hi]
  by_cases hh : b≤H
  · rw [Nat.max_eq_right (by omega : b≤T)]
    exact sufficient (by omega) ht (checks b hb hh) _
  · have hz : ∀ x<1, rumorSeq b b (b*x) (max b T-b)=0 := by
      intro x hx
      rw [show x=0 by omega,Nat.mul_zero,zero_seed]
    rw [show max b T-n=(b-n)+(max b T-b) by omega]
    exact cover (s:=b) (by omega) (by omega : b=b*1) hz _

/-- A sharp constant for every cutoff in a proposed interval. -/
theorem interval {w : Nat} (ha : b≤a) (hb : 1<b) (hl : a≤N) (hr : N≤H)
    (ht : H<T) (checks : ∀ p, 1<p → p≤H → Test p H T)
    (witness : rumorSeq b a w (T-1-a) ≠ 0) :
    Covers N T ∧ ∀ c, Covers N c → T≤c := by
  refine ⟨upper hr ht checks,?_⟩
  intro c hc
  by_cases he : T≤c
  · exact he
  obtain ⟨hstart,hh'⟩ := hc b hb a (by omega) hl
  have hh := hh' (w : Int)
  rw [signed_nat,Int.natCast_eq_zero] at hh
  have hz := absorb hh (T-1-max b c)
  rw [show max b c-a+(T-1-max b c)=T-1-a by omega] at hz
  exact False.elim (witness hz)
end Rumor.Intervals
#print axioms Rumor.Intervals.signed_reduce
#print axioms Rumor.Intervals.sufficient
#print axioms Rumor.Intervals.reuse
#print axioms Rumor.Intervals.interval
