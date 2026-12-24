module

public import DCH.Kinetic.LineMap
import Mathlib.Tactic

/-! The public directory assigns a stable ticket on the first insertion of
a point. Reinsertion reuses the same ticket. A reverse address indexes
the original point in constant time. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Cslib.Algorithms.Lean
open scoped Classical

structure TicketBook where
  index : LineMap.Table
  decode : ℕ → Point
  next : ℕ
  size : index.size ≤ next
  correct : ∀ p i, index.find? (toLex p)=some i → i<next ∧ decode i=p

namespace TicketBook

def empty : TicketBook := ⟨∅,fun _ => (0,0),0,le_rfl,by intro p i h;contradiction⟩

def tag (s : TicketBook) (p : Point) := (s.index.find? (toLex p)).getD 0
def domain (s : TicketBook) : Set Point := {p | ∃ i,s.index.find? (toLex p)=some i}

theorem named (s : TicketBook) {p : Point} (m : p∈s.domain) :
    s.tag p<s.next ∧ s.decode (s.tag p)=p := by
  obtain ⟨i,h⟩ := m
  simpa [tag,h] using s.correct p i h

def push (s : TicketBook) (p : Point) : TicketBook :=
  ⟨(LineMap.write s.index p s.next).ret,Function.update s.decode s.next p,s.next+1,
    (LineMap.write_size ..).trans (Nat.succ_le_succ s.size),by
      intro q i read;rw [LineMap.read_write] at read
      split at read
      next eq => obtain rfl := Option.some.inj read;exact ⟨Nat.lt_succ_self _,by simp [eq]⟩
      next _ => obtain ⟨lt,was⟩ := s.correct q i read
                exact ⟨Nat.lt_succ_of_lt lt,(Function.update_of_ne lt.ne ..).trans was⟩⟩

def intern (s : TicketBook) (p : Point) : TimeM ℕ TicketBook :=
  let z := LineMap.lookup s.index p
  match z.ret with
  | some _ => ⟨s,z.time+1⟩
  | none => ⟨s.push p,z.time+(LineMap.write s.index p s.next).time+3⟩

structure Extends (s t : TicketBook) : Prop where
  old : s.domain⊆t.domain
  tag : ∀ p∈s.domain,t.tag p=s.tag p
  decode : ∀ i<s.next,t.decode i=s.decode i
  grows : s.next≤t.next

theorem Extends.refl (s : TicketBook) : Extends s s := ⟨Set.Subset.rfl,fun _ _ => rfl,fun _ _ => rfl,le_rfl⟩

theorem intern_ok (s : TicketBook) (p : Point) :
    let z := s.intern p
    Extends s z.ret ∧ p∈z.ret.domain ∧ z.ret.next≤s.next+1 ∧ z.time≤4*logBudget s.next+6 := by
  obtain ⟨look,work⟩ := LineMap.lookup_ok s.index p
  have wr := (LineMap.write_ok s.index p s.next).2
  have le := Rebuild.logBudget_mono s.size
  cases read : s.index.find? (toLex p) with
  | none =>
    have r : (s.intern p).ret=s.push p := by simp [intern,look,read]
    have w : (s.intern p).time=(LineMap.lookup s.index p).time+(LineMap.write s.index p s.next).time+3 := by simp [intern,look,read]
    dsimp only;rw [r,w];refine ⟨⟨?_,?_,?_,Nat.le_succ _⟩,?_,le_rfl,by omega⟩
    · rintro q ⟨i,h⟩;refine ⟨i,?_⟩
      change (LineMap.write s.index p s.next).ret.find? (toLex q)=some i
      rw [LineMap.read_write,ite_eq_right (show q≠p from fun e => by subst q;rw [read] at h;contradiction),h]
    · rintro q ⟨i,h⟩;unfold tag push
      rw [LineMap.read_write,ite_eq_right (show q≠p from fun e => by subst q;rw [read] at h;contradiction)]
    · intro i lt; exact Function.update_of_ne lt.ne ..
    · exact ⟨s.next,by change (LineMap.write _ _ _).ret.find? _=_;rw [LineMap.read_write,ite_eq_left rfl]⟩
  | some i =>
    simp only [intern,look,read]
    exact ⟨.refl _,⟨_,read⟩,Nat.le_succ _,by omega⟩

def words (s : TicketBook) := 4*s.index.size+s.next+2
theorem space (s : TicketBook) : s.words≤5*s.next+2 := by unfold words;have := s.size;omega

end TicketBook
end DCH.Parametric.Outer.Catalog
