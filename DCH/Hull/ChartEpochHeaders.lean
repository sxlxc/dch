module

public import DCH.Hull.ChartEpochSeed
import Mathlib.Tactic

/-! Four private registers identify the level, the number of live
points, the point list in scan order, and the arena release chain.
Copying out the two heads suffices for a global deletion rebuild. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ}

structure Header (K : ℕ) where
  level : Fin K
  live : Fin K
  points : Fin K
  arena : Fin K

def slot (i : Fin K) : Fin (9+K) := Fin.natAdd 9 i

theorem slot_ne (i : Fin K) (j : Fin 9) : slot i ≠ port j := by
  intro eq
  have := congrArg Fin.val eq
  simp [slot,port] at this
  omega

namespace Header
variable (H : Header K)

def Level (w : Word) (j : ℕ) : Prop := (j=256 ∧ w=.nil) ∨ w=.scalar j

def Count (w : Word) (n : ℕ) : Prop := (n=0 ∧ w=.nil) ∨ w=.scalar n

structure Stored (j : ℕ) (ps : List Point) (m : Store K 6) : Prop where
  exponent : Level (m.reg H.level) j
  number : Count (m.reg H.live) ps.length
  entries : Entries m.heap (m.reg H.points) ps
  records : ∃ xs, Arena.SpineAt (F:=4) 5 m.heap xs ∧ xs.Nodup ∧ xs.toFinset=m.heap.keys ∧
    m.reg H.arena=Arena.front xs .nil

def heads : Script (9+K) 6 :=
  .seq (assign (.copy (slot H.points) (port 5))) (assign (.copy (slot H.arena) (port 6)))

theorem heads_runs (s : Memory K 6) :
    ∃ t,(H.heads.code (port 0)).Runs s t 3 s.size ∧ t.heap=s.heap ∧
      t.extra=s.extra ∧ t.reg (port 5)=s.extra H.points ∧ t.reg (port 6)=s.extra H.arena := by
  let t := (s.put (port 5) (s.reg (slot H.points))).put (port 6) (s.reg (slot H.arena))
  have eval_ : H.heads.exec s=some t := by
    simp [heads,assign,Script.exec,Atom.exec,Assignment.eval,Store.put,
      Function.update_of_ne (slot_ne _ _),t]
  refine ⟨t,(H.heads.sound (port 0) eval_).1,rfl,?_,?_⟩
  · funext i
    change t.reg (slot i)=s.reg (slot i)
    simp [t,Store.put,Function.update_of_ne (slot_ne _ _)]
  · simp [t,Store.put,port_diff,Store.extra,slot]

def save : Script (9+K) 6 := ops [.assignment (.copy (slot H.live) (port 3)),
  .assignment (.copy (slot H.level) (port 4)),.assignment (.clear (port 0))]

theorem save_runs (s : Memory K 6) :
    ∃ t,(H.save.code (port 0)).Runs s t 6 s.size ∧ t.heap=s.heap ∧
      t.reg (port 3)=s.extra H.live ∧ t.reg (port 4)=s.extra H.level ∧ t.reg (port 0)=.nil ∧
      t.reg (port 5)=s.reg (port 5) ∧ t.reg (port 6)=s.reg (port 6) := by
  let t := ((s.put (port 3) (s.reg (slot H.live))).put (port 4)
    (s.reg (slot H.level))).put (port 0) .nil
  have eval_ : H.save.exec s=some t := by
    simp [save,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,
      Function.update_of_ne (slot_ne _ _),t]
  refine ⟨t,(H.save.sound (port 0) eval_).1,rfl,?_⟩
  simp [t,Store.put,port_diff,Store.extra,slot]

def normalize (K : ℕ) : Script (9+K) 6 :=
  .branch (.equal (port 3) (port 0)) (assign (.constant 0 (port 3))) .skip

theorem normalize_runs (s : Memory K 6) {n : ℕ}
    (number : Count (s.reg (port 3)) n) (empty : s.reg (port 0)=.nil) :
    ∃ t,((normalize K).code (port 0)).Runs s t 2 s.size ∧ t.heap=s.heap ∧
      t.reg (port 3)=.scalar n ∧ t.reg (port 4)=s.reg (port 4) ∧ t.reg (port 0)=.nil ∧
      t.reg (port 5)=s.reg (port 5) ∧ t.reg (port 6)=s.reg (port 6) := by
  rcases number with ⟨rfl,nil⟩|nonempty
  · have eval_ : (normalize K).exec s=some (s.put (port 3) (.scalar 0)) := by
      simp [normalize,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,nil,empty]
    refine ⟨_,((normalize K).sound (port 0) eval_).1,rfl,?_⟩
    simp [Store.put,port_diff,empty]
  · have eval_ : (normalize K).exec s=some s := by
      simp [normalize,Script.exec,Comparison.target,nonempty,empty]
    exact ⟨_,((normalize K).sound (port 0) eval_).1,rfl,nonempty,rfl,empty,rfl,rfl⟩

end Header
end DCH.Primal.Physical.ChartIndex.Growth.Epoch
