module

public import DCH.Hull.ChartBucketRisePatchCross
import Mathlib.Tactic

/-! Construct two independent references from the actual repack and install sequence. The new right page excludes every row in the left directory. -/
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

open NavigationRepack (Resident)
open NavigationPublishSplit (Published available)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open Shield (More marker Visible)
open NavigationSpliceRepack (hide localKept)
open NavigationChildren (start)
open Incremental.ResidentBase (Image emptyImage)
open Merger.Physical.BridgeCode
variable {α : Type} {addr token : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Image} {reg : ℕ} {item₁ item₂ : Item α}
    {A' B : Finset ℕ} {base : Rows 4}




def Crossed (h : Rows 6) (fb : Row) (tag : Point→ℕ) (A B : Finset ℕ)
    (r d p e : ℕ) (sl sr : Sentinels.Symbolic.RecordKeys.Store α) :=
  Cross h fb tag A p e (PageResidentMachine.item r sl.dir) ∧
  Cross h fb tag B r d (PageResidentMachine.item p sr.dir)

theorem publish_cross {α : Type} (child slot : α→ℕ) (s : NavigationPublishSplit.Mem) (r d a : ℕ)
    (fallbackL fallbackR : Sentinels.Symbolic.RecordKeys.Item α) (left right : List (Sentinels.Symbolic.RecordKeys.Item α))
    (arityL arityR : ℕ) (ordinary history : List ℕ) {v n fb tag i j wl wr}
    (resident : NavigationRepack.Resident s.heap r d a v n ordinary history)
    (head : ∃ row,s.heap.lookup d=some row ∧ row 4=wl)
    (dest : s.reg 45=.ptr r) (first : s.reg 17=wl) (second : s.reg 47=wr)
    (lc : s.reg 40=.scalar (arityL:ℝ)) (rc : s.reg 48=.scalar (arityR:ℝ))
    (ln : left≠[]) (rn : right≠[])
    (ltip : Ref child (NavigationPublishSplit.available s.heap r d a ordinary (More A history)) (.tip fallbackL) i)
    (rtip : Ref child (NavigationPublishSplit.available s.heap r d a ordinary (More B history)) (.tip fallbackR) j)
    (lm : Forest child (NavigationPublishSplit.available s.heap r d a ordinary (More A history)) wl (left.map Sentinels.Symbolic.RecordKeys.Page.tip))
    (rm : Forest child (NavigationPublishSplit.available s.heap r d a ordinary (More B history)) wr (right.map Sentinels.Symbolic.RecordKeys.Page.tip))
    (lb : ∀e∈left,NavigationBuildMachine.Bounds child slot fb tag (NavigationPublishSplit.available s.heap r d a ordinary (More A history)) e)
    (rb : ∀e∈right,NavigationBuildMachine.Bounds child slot fb tag (NavigationPublishSplit.available s.heap r d a ordinary (More B history)) e)
    (safe : A⊆(spare s.heap r d a ordinary history).keys)
    (safe' : B⊆(spare s.heap r d a ordinary history).keys)
    (free : ∀i,marker s.heap d=some (.ptr i) → i∉A) :
    let sl := (Sentinels.Symbolic.RecordKeys.Store.pack fallbackL left arityL).ret
    let sr := (Sentinels.Symbolic.RecordKeys.Store.pack fallbackR right arityR).ret
    ∃ t q e time peak,NavigationPublishSplit.program.Runs s t time peak ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧
      Crossed t.heap fb tag A B r d q e sl sr := by
  let inp := s.base (R:=47) (K:=2)
  have safe_ : A⊆(Arena.clearedRows s.heap ordinary).keys := by
    intro j hit
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (safe hit)
    exact Finmap.mem_of_lookup_eq_some (localKept _ (r::d::a::history) _ _ rd)
  obtain ⟨m,ol,nl,firstRun,residentPtr,leftState,lvis,olSize,nlSize,ms,fixed,high,term,lkey⟩ :=
    Rise.repack inp fallbackL left arityL resident head dest first lc ln ltip lm lb safe_
  let x := m.extend (s.extra (R:=47) (K:=2))
  have firstCall := NavigationRepack.program.bank_runs (s.extra (R:=47) (K:=2)) firstRun
  rw [PointerMachine.Store.extend_base] at firstCall
  change spare m.heap r d a ol nl=spare s.heap r d a ordinary history at fixed
  let B' := B∪(r::d::a::ol++nl).toFinset
  have keep : Kept (NavigationPublishSplit.available s.heap r d a ordinary (More B history))
      (Arena.project (mask m.heap B')) := by
    rw [←protected_project,←fixed,around]
    exact fun _ _ hit => hit
  have liveB : B'⊆m.heap.keys := by
    apply Finset.union_subset
    · rw [←fixed] at safe'
      exact safe'.trans (Payload.kept (spare_kept m.heap r d a ol nl))
    exact fun _ hit => Rise.live leftState.resident _ (List.mem_toFinset.mp hit)
  have full_ := NavigationSpliceRepack.localKept m.heap ol
  obtain ⟨p,pR,de⟩ := leftState.resident.tip.field
  have px : x.heap.lookup r=some p := full_ _ _ pR
  let z := (((x.put 17 wr).put 40 (.scalar (arityR:ℝ))).put 47 (.ptr r)).put 48 (.ptr d)
  have select_ : NavigationPublishSplit.select.exec x=some z := by
    simp [NavigationPublishSplit.select,ops,Script.exec,Atom.exec,Assignment.eval,PointerMachine.Store.put,Function.update,z,show x.reg 47=wr from second,
      show x.reg 48=.scalar (arityR:ℝ) from rc,show x.reg 45=.ptr r from residentPtr,px,de]
  let arg := z.base (R:=47) (K:=2)
  obtain ⟨u,q,e,b,or_,nr,secondRun,qptr,rightState,rvis,orSize,nrSize,us,stay,rkey,fresh⟩ :=
    Rise.install arg fallbackR right arityR (w:=wr) rfl rfl rn
      (rtip.mono keep) (rm.mono keep) (fun e hit => (rb e hit).mono keep) liveB
  let y := u.extend (z.extra (R:=47) (K:=2))
  have secondCall := NavigationInstall.program.bank_runs (z.extra (R:=47) (K:=2)) secondRun
  rw [PointerMachine.Store.extend_base] at secondCall
  obtain ⟨p',pr',de'⟩ := rightState.resident.tip.field
  have py : y.heap.lookup q=some p' := NavigationSpliceRepack.localKept _ or_ _ _ pr'
  let t := (y.put 1 (.ptr d)).put 2 (.ptr e)
  have finish_ : NavigationPublishSplit.finish.exec y=some t := by
    simp [NavigationPublishSplit.finish,ops,Script.exec,Atom.exec,Assignment.eval,PointerMachine.Store.put,Function.update,t,show y.reg 48=.ptr d from rfl,
      show y.reg 45=.ptr q from qptr,py,de']
  have all_ := Routine.seq_runs 0 firstCall (Routine.seq_runs 0 (NavigationPublishSplit.select.sound 0 select_).1 (Routine.seq_runs 0 secondCall (NavigationPublishSplit.finish.sound 0 finish_).1))
  have mid : A⊆(spare m.heap r d a ol nl).keys := by rw [fixed];exact safe
  have low := free_bound leftState lvis lkey mid (fun i hit => free i (term.symm.trans hit))
  have high := free_bound rightState rvis rkey (liveB.trans (Payload.kept stay))
    (fun i hit mem => fresh i hit (liveB mem))
  have middle := NavigationSpliceRepack.lift leftState.resident
    (fun i row rd => spare_kept _ q e b or_ nr i row (stay i row rd))
  refine ⟨t,q,e,_,_,all_,rfl,rfl,rfl,qptr,crossed rightState.resident ?_,crossed middle ?_⟩
  · exact Carry.to_slot (low.mono (NavigationSpliceRepack.projected (hide stay A.toList)))
  · dsimp only
    rw [around]
    exact high

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
