module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericInstall
import Mathlib.Tactic

/-! Follow the two actual publication calls through a split. The surviving page is repacked and the new sibling is allocated once. -/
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

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)
open PageEditMachine (keyRow descRow)
open QueryPageMachine (endpoint)
open BTree.Addressed.DirectoryMachine (Stored)
variable {h₀ h₁ h₂ : Rows 4} {lo hi root_ : ℕ}

namespace Numeric
open NavigationCommit (core ParentTip)
open NavigationRetirement (Owned)
open PagePackMachine (Forest)
open Arena (clearedRows)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flag : α→ℕ}
  {s₀ s₁ s₂ : NavigationPageArena.Mem}
  {fallback : Item α} {xs : List (Item α)} {arity : ℕ}
  {prev old : List ℕ} {cell hd_ : ℕ} {head : Word}
  {image : Incremental.ResidentBase.Image}

open NavigationRepack (Resident)
open Patch (Encased)
open NavigationPublishSplit (available_kept)
local notation "Packed" => Sentinels.Symbolic.RecordKeys.Store.pack
variable {ys : List (Item ℕ)} {firstKey : Item ℕ}

structure Output (h : Rows 6) (fb : Row) (tag : Point→ℕ) (slots : ℕ→ℕ) (p : ℕ)
    (a : Layout) (image : Incremental.ResidentBase.Image) (n : ℕ)
    (firstKey : Item ℕ) (ys : List (Item ℕ)) (arity : ℕ) : Prop where
  published : NavigationPublishSplit.Published id slots fb tag h p a.descriptor a.header image n
    a.ordinary a.history (Packed firstKey ys arity).ret (NavigationChildren.start a.children)
  chain : Sequence (Arena.project h) a.children
  pins : Pointers (Arena.project h) a.children ys

local notation "beforeCore" => NavigationPublishSplit.available

set_option maxRecDepth 4096 in
set_option maxHeartbeats 580000 in
theorem twin {time peak} {s t : NavigationPublishSplit.Mem}
    {fallbackL fallbackR : Item ℕ} {left right : List (Item ℕ)} {arityL arityR reg' : ℕ}
    (resident : Resident s.heap p L.descriptor L.header image n prev old)
    (dest : s.reg 45=.ptr p)
    (first : s.reg 17=NavigationChildren.start L.children)
    (second : s.reg 47=NavigationChildren.start R.children)
    (lc : s.reg 40=.scalar (arityL:ℝ)) (rc : s.reg 48=.scalar (arityR:ℝ))
    (ln : left≠[]) (rn : right≠[])
    (ltip : Ref id (beforeCore s.heap p L.descriptor L.header prev old) (.tip fallbackL) i)
    (rtip : Ref id (beforeCore s.heap p L.descriptor L.header prev old) (.tip fallbackR) j)
    (lm : Forest id (beforeCore s.heap p L.descriptor L.header prev old)
      (NavigationChildren.start L.children) (left.map Page.tip))
    (rm : Forest id (beforeCore s.heap p L.descriptor L.header prev old)
      (NavigationChildren.start R.children) (right.map Page.tip))
    (lb : ∀e∈left,Bounds id slots fb tag (beforeCore s.heap p L.descriptor L.header prev old) e)
    (rb : ∀e∈right,Bounds id slots fb tag (beforeCore s.heap p L.descriptor L.header prev old) e)
    (call : NavigationPublishSplit.program.Runs s t time peak)
    (other : t.reg 45=.ptr reg')
    (l_ : Output t.heap fb tag slots p L image n fallbackL left arityL)
    (r_ : Output t.heap fb tag slots reg' R emptyImage 0 fallbackR right arityR) :
    Duplex t.heap fb tag p L (Packed fallbackL left arityL).ret ∧
    Duplex t.heap fb tag reg' R (Packed fallbackR right arityR).ret := by
  let inp := s.base (R:=47) (K:=2)
  obtain ⟨m,ol,nl,_,_,_,_,firstRun,_,_,_,residentPtr,rep,_,_,_,_,_,_,_,fixed,_⟩ :=
    NavigationRepack.repack_runs id slots id (fun _ : ℕ => 0) inp p fallbackL left arityL prev old
      resident first (fun z => (ln z).elim) dest lc ltip lm (fun e mem => lb e (by simpa [ln] using mem))
  let x := m.extend (s.extra (R:=47) (K:=2))
  have firstCall := NavigationRepack.program.bank_runs (s.extra (R:=47) (K:=2)) firstRun
  rw [Store.extend_base] at firstCall
  have keep : Kept (NavigationPublishSplit.available s.heap p L.descriptor L.header prev old) (Arena.project m.heap) := by
    change NavigationPublishSplit.available m.heap p L.descriptor L.header ol nl=NavigationPublishSplit.available s.heap p L.descriptor L.header prev old at fixed
    rw [←fixed];exact available_kept m.heap p L.descriptor L.header ol nl
  have full_ := NavigationSpliceRepack.localKept m.heap ol
  obtain ⟨pr,pR,de⟩ := rep.tip.field
  have px : x.heap.lookup p=some pr := full_ _ _ pR
  let z := (((x.put 17 (NavigationChildren.start R.children)).put 40 (.scalar (arityR:ℝ))).put 47 (.ptr p)).put 48 (.ptr L.descriptor)
  have select_ : NavigationPublishSplit.select.exec x=some z := by
    simp [NavigationPublishSplit.select,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,z,show x.reg 47=(NavigationChildren.start R.children) from second,
      show x.reg 48=.scalar (arityR:ℝ) from rc,show x.reg 45=.ptr p from residentPtr,px,de]
  let arg := z.base (R:=47) (K:=2)
  obtain ⟨u,q,e,_,or_,_,_,_,_,_,install,rep',qptr,_,_,_,_,_,_,_,_,_,stay,_⟩ :=
    NavigationInstall.install_runs id slots arg fallbackR right arityR (w:=(NavigationChildren.start R.children)) rfl rfl rn
      (rtip.mono keep) (rm.mono keep) (fun e hit => (rb e hit).mono keep)
  let y := u.extend (z.extra (R:=47) (K:=2))
  have secondCall := NavigationInstall.program.bank_runs (z.extra (R:=47) (K:=2)) install
  rw [Store.extend_base] at secondCall
  have extended : Preserves m.heap u.heap := fun j row hit => (stay j (Finmap.mem_of_lookup_eq_some hit)).trans hit
  obtain ⟨p',pr',de'⟩ := rep'.tip.field
  have py : y.heap.lookup q=some p' := NavigationSpliceRepack.localKept _ or_ _ _ pr'
  let ret := (y.put 1 (.ptr L.descriptor)).put 2 (.ptr e)
  have finish_ : NavigationPublishSplit.finish.exec y=some ret := by
    simp [NavigationPublishSplit.finish,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,ret,show y.reg 48=.ptr L.descriptor from rfl,
      show y.reg 45=.ptr q from qptr,py,de']
  have all_ := Routine.seq_runs 0 firstCall (Routine.seq_runs 0 (NavigationPublishSplit.select.sound 0 select_).1 (Routine.seq_runs 0 secondCall (NavigationPublishSplit.finish.sound 0 finish_).1))
  have same := PairPage.identical call all_
  subst t
  have done : u.reg 45=.ptr reg' := other
  have left_ := dual (s₀:=inp) (a:=L) resident first ln dest lc ltip lm lb firstRun extended l_.published l_.chain l_.pins
  have right_ := Numeric.install (h:=u.heap) (s₁:=u) (a:=R) (ys:=right) (s₀:=arg) rfl rn (arity:=arityR) rfl (rtip.mono keep) (rm.mono keep)
    (fun e hit => (rb e hit).mono keep) install done (fun _ _ rd => rd) r_.published r_.chain r_.pins
  exact ⟨left_,right_⟩

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
