module

public import DCH.Incremental.MutableQueries
public import DCH.Incremental.Window
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Locate both ends of an insertion window on one mutable tree. The
first search keeps the original root in register fourteen. The second
keeps the first answer there, so both payload handles are available
together for the constant-size bracket or cut test. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.WindowSearchMachine
open PointerMachine Merger Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine BoundaryMachine NeighborPayload
open FingerTree.ReadCode.Block (Heap)
open scoped Classical
abbrev Tree := Columns.TreeMachine.Tree
abbrev Nbr := Merger.Neighbors

def AtRecord (h : Heap 4) (w : Word) : Option Nbr → Prop
  | none => w=.nil
  | some n => Resident h w n

theorem AtRecord.point {h w o} (r : AtRecord h w o) : AtOption h w (o.map Merger.Neighbors.point) := by
  cases o with | none => exact r | some n => exact Resident.point r

theorem search_spec {cmd : Code} {h env read} {test : Nbr → Bool} {S t}
    (rep : MutableQueries.Rep read t h S) (s : Mem) (heap : s.heap=h) (args : Args s env)
    (null : env 15=.nil) (ptr : s.reg 0=root t) (side : Bool)
    (pred : Test cmd h env (situated h read) (test ∘ read)) :
    ∃ u,(search side cmd).Runs s u (beginSearch.cost+1+(((visit side cmd).cost+2)*t.depth+1)) s.size ∧
      u.heap=h ∧ AtRecord h (u.reg 3) (boundary side test (contents read t)).1 ∧ Args u env ∧ u.reg 3=(pick side (test ∘ read) t).getD .nil := by
  obtain ⟨u,run,same,word,saved⟩ := search_runs pred null side t s heap args rep.stored rep.situated ptr
  refine ⟨u,run,same,?_,saved,word⟩
  rw [word,←pick_spec]
  cases e : pick side (test ∘ read) t with
  | none => rfl
  | some w =>
    obtain ⟨v,hit,rfl⟩ := MutableQueries.pick_member t e
    exact All_def.mp rep.payloads v hit

def start : Code := ops [.assignment (.copy 0 14),.assignment (.copy 1 12),.assignment (.copy 2 13),.assignment (.clear 15)]
def started (s : Mem) := (((s.put 14 (s.reg 0)).put 12 (s.reg 1)).put 13 (s.reg 2)).put 15 .nil
def changeSide : Code := ops [.assignment (.copy 14 0),.assignment (.copy 3 14)]
def changedSide (s : Mem) := (s.put 0 (s.reg 14)).put 14 (s.reg 3)
def choose (endpoints side : Bool) := if endpoints then endpointTest side else columnTest side
def criterion (ends side : Bool) (p : Point) (N : Nbr) :=
  if ends then keep side p N else if side then decide (key N≤p.1) else decide (p.1≤key N)

theorem test_choose (ends side : Bool) (p : Point) (h : Heap 4) (env : Fin 16 → Word) (read : Word → Nbr)
    (null : env 15=.nil) (x : env 12=.scalar p.1) (y : env 13=.scalar p.2) :
    Test (choose ends side) h env (situated h read) (criterion ends side p ∘ read) := by
  cases ends
  · exact ⟨fun s w mem args eq rep => (column_test h env p.1 x read side).eval s w mem args eq rep.1⟩
  · exact endpoint_test h env p side read null x y

def pair (ends : Bool) : Routine 16 4 := .seq 0 (start.code 0) (.seq 0 (search true (choose ends true))
  (.seq 0 (changeSide.code 0) (search false (choose ends false))))

def pairRate (ends : Bool) := start.cost+changeSide.cost+2*beginSearch.cost+
  (visit true (choose ends true)).cost+(visit false (choose ends false)).cost+16

theorem pair_runs {read t h S} (rep : MutableQueries.Rep read t h S) (s : Mem) (heap : s.heap=h)
    (ends : Bool) (p : Point) (ptr : s.reg 0=root t) (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ u,(pair ends).Runs s u (pairRate ends*(t.depth+1)) s.size ∧ u.heap=h ∧
      AtRecord h (u.reg 14) (boundary true (criterion ends true p) (contents read t)).1 ∧
      AtRecord h (u.reg 3) (boundary false (criterion ends false p) (contents read t)).1 ∧
      u.reg 12=.scalar p.1 ∧ u.reg 13=.scalar p.2 ∧ u.reg 15=.nil ∧
      u.reg 14=(pick true (criterion ends true p ∘ read) t).getD .nil ∧
      u.reg 3=(pick false (criterion ends false p ∘ read) t).getD .nil := by
  let a := started s
  have boot : start.exec s=some a := rfl
  obtain ⟨b,left_,bh,l,fromA,wl⟩ := search_spec rep a heap (env:=a.reg) (fun _ _ => rfl) rfl ptr true
    (test_choose ends true p h _ read rfl x y)
  let z := changedSide b
  have swap : changeSide.exec b=some z := rfl
  have zx : z.reg 12=.scalar p.1 := (fromA 12 (by decide)).trans x
  have zy : z.reg 13=.scalar p.2 := (fromA 13 (by decide)).trans y
  have nil_ : z.reg 15=.nil := fromA 15 (by decide)
  have root_ : z.reg 0=root t := (fromA 14 (by decide)).trans ptr
  obtain ⟨u,right_,uh,r,fromZ,wr⟩ := search_spec rep z bh (env:=z.reg) (fun _ _ => rfl) nil_ root_ false
    (test_choose ends false p h _ read nil_ zx zy)
  have held : u.reg 14=b.reg 3 := fromZ 14 (by decide)
  refine ⟨u,?_,uh,held ▸ l,r,(fromZ 12 (by decide)).trans zx,(fromZ 13 (by decide)).trans zy,(fromZ 15 (by decide)).trans nil_,held.trans wl,wr⟩
  have whole := Routine.seq_runs 0 (start.sound 0 boot).1 (Routine.seq_runs 0 left_ (Routine.seq_runs 0 (changeSide.sound 0 swap).1 right_))
  apply whole.mono
  · unfold pairRate
    nlinarith [Nat.zero_le ((start.cost+changeSide.cost+2*beginSearch.cost+12)*t.depth)]
  · have bs : b.size=s.size := congrArg (fun h => h.keys.card) (bh.trans heap.symm)
    change max s.size (max s.size (max b.size b.size))≤s.size;simp [bs]

end DCH.Incremental.WindowSearchMachine
