module

public import DCH.Hull.ChartGroupNativeRetire
import Mathlib.Tactic

/-! Issue one command with a retired list and a counted replacement chain in the journal port format. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

abbrev Change := List Point × List Point
variable {cs : List Change} {c : Change} {after_ : Word}

def changeOf (e : Birth rep) : Change := (e.retired.flatten,e.chain)

/-- The second argument to a publish command points to a counted
chain, so the recipient can traverse chunks without searching for an end. -/
def Counted (d : JoinDelete.Physical.Directory) (H : Rows 9) (w : Word) (ps : List Point) :=
  ∃i v,w=.ptr i ∧ H.lookup i=some v ∧ Stream d H (v 1) ps ∧ v 2=.scalar ps.length

theorem Counted.more (q : Counted d H w ps) (ext : Extends H J) : Counted d J w ps := by
  obtain ⟨i,v,rfl,rd,src,sz⟩ := q
  exact ⟨_,_,rfl,ext _ _ rd,src.more ext,sz⟩

theorem PointsTo.counted (q : PointsTo d H w l) : Counted d H w (UpperChain l.lines) := by
  obtain ⟨i,v,ptr,hit,src⟩ := q.stream
  obtain ⟨_,⟨root⟩⟩ := q
  have eq : root.node=i := Word.ptr.inj (root.handle.symm.trans ptr)
  have count := root.count
  rw [FingerTree.Code.read,eq,hit,Option.map_some] at count
  refine ⟨_,_,ptr,hit,src,?_⟩
  rw [←root.hull.points,List.length_map]
  exact Option.some.inj count

/-- Fields zero through three are the four ports of Driver.fetch.
A nil in field one selects the publish branch, even with an empty input. -/
def Commands (d : JoinDelete.Physical.Directory) (H : Rows 9) : Word → List Change → Prop
  | w,[] => w=.nil
  | w,c::cs => ∃i v,w=.ptr i ∧ H.lookup i=some v ∧ v 1=.nil ∧
      Stream d H (v 2) c.1 ∧ Counted d H (v 3) c.2 ∧ Commands d H (v 0) cs

theorem Commands.more (q : Commands d H w cs) (ext : Extends H J) : Commands d J w cs := by
  induction cs generalizing w with
  | nil => exact q
  | cons c cs ih =>
    obtain ⟨i,v,rfl,hit,kind,old,cur,tail⟩ := q
    exact ⟨_,_,rfl,ext _ _ hit,kind,old.more ext,cur.more ext,ih tail⟩

def issue : Fragment := ops [.write 7 0 6,.write 7 2 2,.write 7 3 5,.assignment (.copy 7 6)]
def submit : Controller := .seq 11 addEntry (issue.code 11)

def issued (s : Registers) : Registers :=
  ⟨((s.put 7 (.ptr (fresh s))).put 6 (.ptr (fresh s))).reg,
    s.heap.insert (fresh s) (entry (s.reg 6) .nil (s.reg 2) (s.reg 5) .nil)⟩

theorem submit_runs (s : Registers) (old : Stream d s.heap (s.reg 2) c.1)
    (src : Counted d s.heap (s.reg 5) c.2) (tail : Commands d s.heap (s.reg 6) cs) :
    let t := issued s
    submit.Runs s t 10 (s.size+1) ∧ Extends s.heap t.heap ∧
      Commands d t.heap (t.reg 6) (c::cs) := by
  obtain ⟨run,free⟩ := addEntry_runs s
  have data : Function.update (Function.update (Function.update
      (fun _ : Fin 9 => Word.nil) 0 (s.reg 6)) 2 (s.reg 2)) 3 (s.reg 5)=
      entry (s.reg 6) .nil (s.reg 2) (s.reg 5) .nil := by
    funext i;fin_cases i <;> rfl
  have ev : issue.exec (extended s)=some (issued s) := by
    simp [issue,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,extended,data,issued]
  have ext : Extends s.heap (issued s).heap := Extends.insert _ _ _ free
  exact ⟨(Routine.seq_runs 11 run (issue.sound 11 ev).1).mono le_rfl
    (max_le le_rfl run.output_size),ext,fresh s,_,rfl,Finmap.lookup_insert _,rfl,
    old.more ext,src.more ext,tail.more ext⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
