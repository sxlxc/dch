module

public import DCH.Hull.ChartBucketRiseNewPage
import Mathlib.Tactic

/-! Register a physically installed page and keep all high registers.
For a sibling this includes the pointer to the other split page. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}


def admitPage : Local := PairPage.enroll.bank 16

theorem admitPage_runs (old : Detached c src.heap m epoch) (slot : Vacant c m src.heap p hd)
    (unused : ¬c.active i) (ptr : src.reg 45=.ptr p) :
    ∃dst post b,admitPage.Runs src dst 53 (src.size+4) ∧
      NewPage c post m b src.heap dst.heap epoch i p hd ∧ dst.reg 0=.ptr p ∧
      dst.reg 47=src.reg 47 ∧ dst.reg 48=src.reg 48 := by
  obtain ⟨w,rd,_⟩ := slot.page.ports
  let low := src.base (R:=47) (K:=16)
  obtain ⟨t,book,run,step,ret⟩ := register_runs (s:=low) old slot unused ptr rd
  have call := PairPage.enroll.bank_runs (src.extra (R:=47) (K:=16)) run
  unfold low at call
  rw [Store.extend_base] at call
  refine ⟨_,expand c book i p (.ptr p),Enrol.extend m p hd,call,
    ⟨old,slot,unused,⟨w,rd,step⟩,rfl,rfl⟩,?_,rfl,rfl⟩
  change (t.extend (src.extra (R:=47) (K:=16))).reg (Fin.castAdd 16 0)=_
  simp only [Store.extend,Fin.addCases_left,ret]

theorem Detached.restamp (old : Detached c h m epoch) (same : out.db=epoch.db) :
    Detached c h m out := by
  change At (pause c) h m (detach epoch) at old
  have joint : Joint c.registry c.extra c.pages c.page c.point h out.db.links m := by
    rw [same]
    exact old.joint
  refine ⟨⟨⟨∅,rfl,fun _ _ rd => by simp at rd,by simp⟩,by simp [detach,Sentinels.Symbolic.Root.nodes]⟩,
    joint,?_,?_,?_,?_⟩
  · simp only [detach,same];exact old.aligned
  · simp only [detach,same];exact old.valid
  · simp only [detach,same];exact old.distinct
  · simp only [detach,same];exact old.bound

def arrange : Split.Log.Code := ops [.assignment (.copy 0 1),.assignment (.copy 0 48),.assignment (.copy 47 0)]
def sibling : Local := .seq 62 admitPage (arrange.code 62)

theorem sibling_runs (st : Stage c post epoch fb x z o a r u b source q)
    (made : Divided c post epoch fb x z o a r u v (b (c.page z.1)) A l k' j p d hd ord nav ord' nav')
    (unused : ¬post.active (epoch.tree.fresh+2)) :
    ∃dst P b',sibling.Runs v dst 60 (v.size+4) ∧
      NewPage post P b b' v.heap dst.heap epoch (epoch.tree.fresh+2) p hd ∧
      dst.reg 0=.ptr (c.page z.1) ∧ dst.reg 1=.ptr p ∧
      dst.reg 47=.ptr (c.page z.1) ∧ dst.reg 48=.ptr p := by
  have prior : Detached post v.heap b epoch :=
    (detached st.old.index (made.joint st)).restamp rfl
  obtain ⟨t,P,b',run,step,ptr,old,_⟩ := admitPage_runs prior (made.vacant st) unused made.right
  have first := old.trans made.left
  let dst := ((t.put 1 (.ptr p)).put 48 (.ptr p)).put 0 (.ptr (c.page z.1))
  have copy : arrange.exec t=some dst := by
    simp [arrange,dst,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,ptr,first]
  have all_ := Routine.seq_runs 62 run (arrange.sound 62 copy).1
  exact ⟨dst,P,b',all_.mono (by decide) (max_le le_rfl run.output_size),step,rfl,rfl,first,rfl⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
