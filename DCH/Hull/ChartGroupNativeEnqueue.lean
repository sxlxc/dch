module

public import DCH.Hull.ChartGroupNativeCharges
import Mathlib.Tactic

/-! Issue the first singleton and all bulk publications. This routine only allocates, and reads no caller storage after it is retired. -/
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

variable {cs : List Change} {c : Change} {after_ : Word}

open Catalog IntervalTree
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {db : Slot.Table (epochHeight j)}

def singleArgs : Fragment := ops [.assignment (.clear 2),.assignment (.copy 22 5)]
def enqueueAll : Controller := .seq 11 publications (.seq 11 (singleArgs.code 11) submit)

theorem enqueueAll_runs (v : Tagged hs hp j) (p : Point) (big room fresh_) (s : Registers)
    (leaf : PointsTo d s.heap (s.reg 22) ((BlockState.primary hs).singleton p).ret)
    (log : Reports hs d s.heap .nil (v.data.frame.add p big room fresh_).data.primary.births (s.reg 23)) :
    let job := Journal.emitAdd v p big room fresh_
    let es := (v.data.frame.add p big room fresh_).data.primary.births
    ∃t,enqueueAll.Runs s t (64*job.primary+29) (s.size+(2*job.primary+1)) ∧
      Extends s.heap t.heap ∧ t.reg 4=s.reg 4 ∧ t.reg 22=s.reg 22 ∧
      Commands d t.heap (t.reg 6) (added p es) := by
  obtain ⟨u,loop,ext,root,saved,tail⟩ := publications_runs hs s log
  let x := (u.put 2 .nil).put 5 (u.reg 22)
  have ev : singleArgs.exec u=some x := by
    simp [singleArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,x]
  have singleton : Counted d x.heap (x.reg 5) [p] := by
    have one := (leaf.more ext).counted
    rw [show ((BlockState.primary hs).singleton p).ret.lines={p} from (BlockState.primary hs).leaf_set p,BlockState.singleton_chain,←saved] at one
    exact one
  obtain ⟨put,growth,output⟩ := submit_runs (c:=([],[p])) x rfl singleton tail
  have run := Routine.seq_runs 11 loop (Routine.seq_runs 11 (singleArgs.sound 11 ev).1 put)
  have cap := loop.output_size
  have cost := queue_price v p big room fresh_
  dsimp only at cost ⊢
  refine ⟨_,run.mono ?_ ?_,ext.trans growth,root,saved,output⟩
  · rw [show singleArgs.cost=4 from rfl];omega
  · change max _ (max _ (u.size+1))≤_
    omega

open RecordFields in
theorem growing_enqueueAll : RecordFields.Growing enqueueAll := by
    have alloc : Growing addEntry := by
      intro pc;simp only [addEntry,Arena.blankPtr];split <;> trivial
    have put : Growing submit := alloc.seq (script_effect true _ _) _
    have loop : Growing copyLoop := (alloc.seq (script_effect true _ _) _).loop _ _
    have read_ : Growing readRoot := (script_effect true _ _).seq loop _
    have slots : Growing slotRows :=
      (script_effect true _ _).seq (read_.seq (script_effect true _ _) _) _
    have old : Growing inputs := read_.seq ((script_effect true _ _).seq (slots.loop _ _) _) _
    have restore_ : Growing restore := (script_effect true _ _).seq loop _
    have load_ : Growing opening := (script_effect true _ _).seq (old.seq restore_ _) _
    have post : Growing issueOne := load_.seq (put.seq (script_effect true _ _) _) _
    have all_ : Growing publications := (script_effect true _ _).seq (post.loop _ _) _
    exact all_.seq ((script_effect true _ _).seq put _) _

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
