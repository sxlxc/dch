module

public import DCH.Hull.ChartSlotOwnerJournal
import Mathlib.Tactic

/-! The source slot comes directly from the incidence handle. A bounded walk of rank zero distinguishes true singleton blocks from longer-lived blocks whose upper chain has shrunk. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

def stopping : Note :=
  .branch (.equal 1 3) (assign (.constant 1 2))
    (.branch (.equal 1 8) (assign (.constant 1 2)) (assign (.clear 2)))
def seek : Note := .seq (.atom (.read 1 0 1)) stopping
def startSeek : Note := .seq (ops [.read 33 3 8,.read 8 0 8,.read 10 0 1,.assignment (.clear 3)]) stopping
def bottomLoop : Code37 := .repeatWhile test 0 (seek.code 0)
def probe : Code37 := .seq 0 (startSeek.code 0) bottomLoop
def atZero : Comparison 37 := .equal 1 8

def searching (s : Desk) := s.put 2 (if s.reg 1=.nil ∨ s.reg 1=s.reg 8 then .scalar 1 else .nil)
def Searching (s : Desk) :=
  s.reg 3=.nil ∧ test.target s=some (decide (s.reg 1≠.nil ∧ s.reg 1≠s.reg 8))

theorem stopping_exec (s : Desk) (zero : s.reg 3=.nil) :
    stopping.exec s=some (searching s) ∧ Searching (searching s) := by
  by_cases eq : s.reg 1=.nil <;> by_cases hit : s.reg 1=s.reg 8 <;>
    simp [stopping,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,
      searching,eq,hit,zero,Searching,test]

theorem raw_first {i : ℕ} {u : Slot.Row} (over_ : Over m H) (packed_ : Packed H w mate)
    (rd : m.lookup i=some u) :
    ∃z,w.lookup i=some z ∧ z 0=u 0 := by
  obtain ⟨v,hit,rfl⟩ := over_.lookup rd
  obtain ⟨z,found,fields⟩ := (packed_.at_ _ _ hit).low
  exact ⟨_,found,fields 0⟩

theorem bottomLoop_runs (s : Desk) (on_ : Searching s) (eq : s.heap=w ∪ frame)
    (over_ : Over m H) (packed_ : Packed H w mate)
    (slot : s.reg 8=.ptr a) (line : Slot.Chain tab.addr m rs)
    (ptr : s.reg 1=Slot.first tab.addr rs) :
    ∃t,bottomLoop.Runs s t (8*rs.length+1) s.size ∧ t.heap=s.heap ∧ Held s t ∧
      atZero.target t=some (decide (a∈rs.map tab.addr)) := by
  induction rs generalizing s with
  | nil =>
    change s.reg 1=.nil at ptr
    have stop : test.target s=some false := by rw [on_.2,ptr];rfl
    exact ⟨s,Routine.while_done stop,rfl,fun _ _ => rfl,by rw [atZero,Comparison.target,ptr,slot];rfl⟩
  | cons r rs ih =>
    change s.reg 1=.ptr (tab.addr r) at ptr
    by_cases same : tab.addr r=a
    · have stop : test.target s=some false := by rw [on_.2,ptr,same,slot];simp
      refine ⟨s,(Routine.while_done stop).mono (by omega) le_rfl,rfl,fun _ _ => rfl,?_⟩
      simp [atZero,Comparison.target,ptr,same,slot]
    have go : test.target s=some true := by rw [on_.2,ptr,slot];simp [same]
    obtain ⟨⟨v,rd,next_⟩,tail⟩ := line
    obtain ⟨z,read_,first_⟩ := raw_first over_ packed_ rd
    let u := s.put 1 (z 0)
    have hit : s.heap.lookup (tab.addr r)=some z := by
      rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read_),read_]
    have ev : seek.exec s=some (searching u) := by
      have low : (Atom.read 1 0 1).exec s=some u := by simp [Atom.exec,u,hit,ptr]
      rw [seek,Script.exec,Script.exec,low];exact (stopping_exec u on_.1).1
    have keep : Held s (searching u) := by
      intro i hi
      have ne (j : Fin 37) (lt : j.val<4) : i≠j := fun eq => Nat.not_lt_of_ge hi (eq.symm ▸ lt)
      simp [u,searching,Store.put,Function.update_of_ne (ne 1 (by decide)),
        Function.update_of_ne (ne 2 (by decide))]
    obtain ⟨t,run,heap,saved,check⟩ := ih (searching u) (stopping_exec u on_.1).2 eq slot tail
      (first_.trans next_)
    have full := Routine.while_step (reg:=0) go (seek.sound 0 ev).1 run
    have price : Script.cost seek=5 := rfl
    rw [List.length_cons]
    refine ⟨t,full.mono (by omega) (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),heap,keep.trans saved,?_⟩
    simpa [Ne.symm same] using check

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
