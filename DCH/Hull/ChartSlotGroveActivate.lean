module

public import DCH.Hull.ChartSlotGroveSeek
import Mathlib.Tactic

/-! Load the bottom header by its real occurrence, preserving the predecessor in register 8 through both Replace operations. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

def activate : Descent.Fragment :=
  ops [.assignment (.copy 2 8),.assignment (.copy 3 2),.read 3 2 1]

def Hands (s t : Machine) := ∀i : Fin 37,i∈[5,10,12,13,14,33,34,35,36] → t.reg i=s.reg i

def Called (e : Destination hs ranks d p K) (t : Machine) :=
  t.reg 0=.ptr (d.base p) ∧ t.reg 1=.ptr e.scene.root ∧ t.reg 2=.ptr e.scene.x.addr ∧
    t.reg 8=e.back

theorem activate_runs (ok : Descent.Ready s K mate m frame)
    (here : Cursor s (d.base p) e.scene.x.addr e.back) :
    ∃t,(activate.code 0).Runs s t 6 s.size ∧ t.heap=s.heap ∧ Hands s t ∧
      Descent.Ready t K mate m frame ∧ Called e t := by
  have read := Merger.Physical.SourceSplice.Extends.read e.more e.scene.top_level.level
  obtain ⟨r,hit,tag⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨⟨u,hu,ptr,_⟩,_⟩ := ok.access hit
  let t := ((s.put 8 (s.reg 2)).put 2 (s.reg 3)).put 1 (u 2)
  have ev : activate.exec s=some t := by
    simp [activate,ops,Script.exec,Atom.exec,Store.put,Assignment.eval,here.cell,hu,t]
  refine ⟨t,(activate.sound 0 ev).1,rfl,?_,⟨ok.heap,ok.dis,ok.packed_,ok.release⟩,
    ⟨here.arg,ptr.trans tag,here.cell,here.prev_⟩⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

namespace Destination

variable (e : Destination hs ranks d p K)

def input := inputsAt false e.scene.leftBlock.lines e.scene.rightBlock.lines
def output := e.input.replace e.scene.side p []
def report := e.input.report e.output

structure Complete (e : Destination hs ranks d p K) (s t : Machine) (L : Rows 9) : Prop where
  issued : Called e s
  legal : Merger.LegalReplace e.input e.scene.side p []
  result : SingletonEdit.Join.Accepted (expand e.scene.pair e.more) s e.scene.x p e.scene.side
    e.scene.other_side t L
  head : Nonempty (Root d L (if e.scene.side then e.scene.leftBlock.lines else e.scene.rightBlock.lines)
    (.ptr e.scene.root))
  saved : SingletonEdit.Join.Caller s t e.scene.x.addr
  back : t.reg 8=e.back

end Destination

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
