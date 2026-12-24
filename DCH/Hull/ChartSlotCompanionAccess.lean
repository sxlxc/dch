module

public import DCH.Hull.ChartSlotCompanionFind
import Mathlib.Tactic

/-! A logical read or write costs at most 25 steps and one temporary companion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

variable {s u : Machine R} {reg : Fin R → Word} {p d : Fin R} {f : Fin 11}

def read (p : Fin R) (f : Fin 11) (d : Fin R) : Call R :=
  if f.val<7 then (Atom.read (port p) (field f) (port d)).code
  else .seq (head R) (prepare p) (Atom.read (copyTo R) (field f) (port d)).code

def write (p : Fin R) (f : Fin 11) (d : Fin R) : Call R :=
  if f.val<7 then (Atom.write (port p) (field f) (port d)).code
  else .seq (head R) (prepare p) (Atom.write (copyTo R) (field f) (port d)).code

theorem field_early (lt : f.val<7) : field f=⟨f.val,by omega⟩ := Fin.ext (ite_eq_left lt)

theorem Pair.early (pair : Pair h z xs i v) (lt : f.val<7) :
    ∃r,h.lookup i=some r ∧ r (field f)=v f := by
  cases pair with
  | plain rd => exact ⟨_,rd,by rw [field_early lt];rfl⟩
  | split rd =>
    refine ⟨_,rd,?_⟩
    have h7 : field f≠7 := by intro eq;have h : (field f).val=7 := congrArg Fin.val eq;rw [field_early lt] at h;exact (Nat.ne_of_lt lt) h
    have h8 : field f≠8 := by intro eq;have h : (field f).val=8 := congrArg Fin.val eq;rw [field_early lt] at h;change f.val=8 at h;omega
    rw [mask,Function.update_of_ne h8,Function.update_of_ne h7,field_early lt];rfl

theorem read_runs (ok : View H reg s z xs) (ptr : reg p=.ptr i) (rd : H.lookup i=some v)
    (f : Fin 11) (d : Fin R) :
    ∃t ys,(read p f d).Runs s t 25 (s.size+1) ∧
      View H (Function.update reg d (v f)) t z ys ∧ ys.length≤xs.length+1 := by
  by_cases lt : f.val<7
  · obtain ⟨r,hit,e⟩ := (ok.data.at_ _ _ rd).early lt
    have load : (Atom.read (port p) (field f) (port d)).exec s=some (s.put (port d) (v f)) := by
      simp [Atom.exec,ok.ports,ptr,hit,e]
    rw [read,ite_eq_left lt]
    exact ⟨_,_,(Atom.sound load).1.mono (by decide) (Nat.le_succ _),ok.put d (v f),Nat.le_succ _⟩
  obtain ⟨u,b,ys,w,get,now,access,small⟩ := prepare_runs ok ptr rd
  have load : (Atom.read (copyTo R) (field f) (port d)).exec u=some (u.put (port d) (v f)) := by
    simp [Atom.exec,access.addr,access.second,high_get _ _ _ lt]
  rw [read,ite_eq_right lt]
  exact ⟨_,_,(Routine.seq_runs _ get (Atom.sound load).1).mono le_rfl
    (max_le le_rfl get.output_size),now.put d (v f),small⟩

theorem write_runs (ok : View H reg s z xs) (ptr : reg p=.ptr i) (rd : H.lookup i=some v)
    (f : Fin 11) (d : Fin R) :
    ∃t ys,(write p f d).Runs s t 25 (s.size+1) ∧
      View (H.insert i (Function.update v f (reg d))) reg t z ys ∧ ys.length≤xs.length+1 := by
  by_cases lt : f.val<7
  · obtain ⟨r,hit,e⟩ := (ok.data.at_ _ _ rd).early lt
    let t := {s with heap:=s.heap.insert i (Function.update r (field f) (reg d))}
    have store : (Atom.write (port p) (field f) (port d)).exec s=some t := by
      simp [Atom.exec,ok.ports,ptr,hit,t]
    rw [write,ite_eq_left lt]
    refine ⟨_,_,(Atom.sound store).1.mono (by decide) (Nat.le_succ _),
      ⟨⟨?_,ok.stamp,ok.zero⟩,ok.ports⟩,Nat.le_succ _⟩
    unfold t;rw [field_early lt];exact ok.data.update_body rd hit lt
  obtain ⟨u,b,ys,w,get,now,access,small⟩ := prepare_runs ok ptr rd
  let t := {u with heap:=u.heap.insert b (Function.update (highPart v i w) (field f) (reg d))}
  have store : (Atom.write (copyTo R) (field f) (port d)).exec u=some t := by
    simp [Atom.exec,access.addr,access.second,now.ports,t]
  rw [write,ite_eq_right lt]
  exact ⟨_,_,(Routine.seq_runs _ get (Atom.sound store).1).mono le_rfl (max_le le_rfl get.output_size),
    ⟨⟨now.data.update_high rd access.first access.second access.pair _ lt,now.stamp,now.zero⟩,
      now.ports⟩,small⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
