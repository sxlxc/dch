module

public import DCH.Hull.ChartBucketRisePatchScreenBuild
public import DCH.Hull.ChartBucketRisePatchCrossFrame
import Mathlib.Tactic

/-! Retain both page directories across physical child-list partitioning. -/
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

open NavigationPartition (separated)
theorem partition_screen {α : Type} (child slot : α→ℕ) (s : NavigationPublishSplit.Mem) (r d a : ℕ)
    (pre : List Cell) (c : Cell) (tail : List Cell) (fallbackL fallbackR : Sentinels.Symbolic.RecordKeys.Item α)
    (left right : List (Sentinels.Symbolic.RecordKeys.Item α)) (arityR : ℕ) (ord nav : List ℕ) {v n fb tag i j}
    (resident : NavigationRepack.Resident (externalHeap s.heap (pre++c::tail)) r d a v n ord nav)
    (spine : Spine s.heap (pre++c::tail)) (head : ∃ row,s.heap.lookup d=some row ∧ row 4=NavigationChildren.start (pre++c::tail))
    (dest : s.reg 45=.ptr r) (degree : s.reg 26=.scalar ((pre.length+1:ℕ):ℝ)) (rc : s.reg 48=.scalar (arityR:ℝ))
    (ln : left≠[]) (rn : right≠[])
    (ltip : Ref child (NavigationPublishSplit.available (externalHeap s.heap (pre++c::tail)) r d a ord (More A nav)) (.tip fallbackL) i)
    (rtip : Ref child (NavigationPublishSplit.available (externalHeap s.heap (pre++c::tail)) r d a ord (More A nav)) (.tip fallbackR) j)
    (leftRefs : List.Forall₂ (fun z e => Ref child (NavigationPublishSplit.available (externalHeap s.heap (pre++c::tail)) r d a ord (More A nav))
      (.tip e) z.descriptor) (pre++[c]) left)
    (rightRefs : List.Forall₂ (fun z e => Ref child (NavigationPublishSplit.available (externalHeap s.heap (pre++c::tail)) r d a ord (More A nav))
      (.tip e) z.descriptor) tail right)
    (bounds : ∀e∈left++right,NavigationBuildMachine.Bounds child slot fb tag (NavigationPublishSplit.available (externalHeap s.heap (pre++c::tail)) r d a ord (More A nav)) e)
    (safe : A⊆(spare (externalHeap s.heap (pre++c::tail)) r d a ord nav).keys)
    (free : ∀i,marker s.heap d=some (.ptr i) → i∉A) :
    let sl := (Sentinels.Symbolic.RecordKeys.Store.pack fallbackL left (pre.length+1)).ret
    let sr := (Sentinels.Symbolic.RecordKeys.Store.pack fallbackR right arityR).ret
    ∃t q e time peak,NavigationPartition.program.Runs s t time peak ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧
      ScreenPair child slot t.heap fb tag (A∪(cells tail).toFinset) (A∪(cells (pre++[c])).toFinset) r d q e sl sr := by
  let cs := pre++c::tail
  let ls := pre++[c]
  let inp := s.base (R:=47) (K:=2)
  obtain ⟨p,pr,pd⟩ := resident.tip.field
  have phys : s.heap.lookup r=some p := localKept _ (cells cs) _ _ (localKept _ ord _ _ pr)
  obtain ⟨m,cut,ms,_,lhs,rhs,rHead,destM,dm,gM,frame,rest⟩ := NavigationCut.split_runs inp pre c tail r d spine ⟨_,phys,pd⟩ head dest degree
  let x := m.extend (s.extra (R:=47) (K:=2))
  have actual := NavigationCut.program.bank_runs (s.extra (R:=47) (K:=2)) cut
  rw [PointerMachine.Store.extend_base] at actual
  change externalHeap x.heap cs=externalHeap s.heap cs at rest
  have leftHd : NavigationChildren.start cs=NavigationChildren.start ls := by cases pre <;> rfl
  have old := separated resident
  have memCut : c.address∈cells cs := List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)
  have nc := (old c.address memCut).1
  have nd : d≠c.address := fun eq => nc (by simp [eq])
  obtain ⟨row,dr,list⟩ := head
  have dx : x.heap.lookup d=some row := (frame d nd).trans dr
  let z := ((x.put 47 (NavigationChildren.start tail)).put 17 (NavigationChildren.start ls)).put 40 (.scalar ((pre.length+1:ℕ):ℝ))
  have prep : NavigationPartition.select.exec x=some z := by
    simp [NavigationPartition.select,ops,Script.exec,Atom.exec,Assignment.eval,PointerMachine.Store.put,Function.update,z,show x.reg 17=NavigationChildren.start tail from rHead,
      show x.reg 46=.ptr d from dm,dx,list.trans leftHd,show x.reg 26=.scalar ((pre.length+1:ℕ):ℝ) from gM.trans degree]
  have local_ : NavigationRepack.Resident (externalHeap z.heap cs) r d a v n ord nav := rest ▸ resident
  have full_ := NavigationSpliceRepack.lift local_ (localKept z.heap (cells cs))
  have splitCells : cells cs=cells ls++cells tail := by simp [cs,ls,cells,List.append_assoc]
  have earlier : ∀i∈cells ls,i∈cells cs := fun _ hi => splitCells ▸ List.mem_append_left _ hi
  have later : ∀i∈cells tail,i∈cells cs := fun _ hi => splitCells ▸ List.mem_append_right _ hi
  have nd : (cells cs).Nodup := spine.unique
  rw [splitCells,List.nodup_append] at nd
  have disjoint : ∀i∈cells ls,i∉cells tail := fun _ hi bad => nd.2.2 _ hi _ bad rfl
  have focus : externalHeap z.heap cs=externalHeap s.heap (pre++c::tail) := rest
  obtain ⟨lsafe,low,leftTree⟩ := isolation local_ lhs.chain rhs.chain earlier later disjoint
    (A:=A) (addr:=child) (es_:=left) (focus ▸ safe) (focus ▸ leftRefs)
  obtain ⟨rsafe,high,rightTree⟩ := isolation local_ rhs.chain lhs.chain later earlier
    (fun _ hi bad => disjoint _ bad hi) (A:=A) (addr:=child) (es_:=right) (focus ▸ safe) (focus ▸ rightRefs)
  rw [focus] at low high
  have tip_ (i) (hit : marker z.heap d=some (.ptr i)) : i∉A∪(cells tail).toFinset := by
    have same : marker z.heap d=marker s.heap d :=
      congrArg (Option.map (fun v : Fin 6→Word => v 2)) (dx.trans dr.symm)
    exact fun mem => (Finset.mem_union.mp mem).elim (free i (same.symm.trans hit))
      (fun h => cell_free local_ hit (later _ (List.mem_toFinset.mp h)))
  obtain ⟨t,q,e,_,_,run,done⟩ := publish_screen child slot z r d a fallbackL fallbackR left right
    (pre.length+1) arityR ord nav full_ ⟨_,dx,list.trans leftHd⟩ destM rfl rfl rfl rc ln rn
    (ltip.mono low) (rtip.mono high) leftTree rightTree
    (fun e mem => (bounds e (List.mem_append_left _ mem)).mono low)
    (fun e mem => (bounds e (List.mem_append_right _ mem)).mono high) lsafe rsafe tip_
  exact ⟨t,q,e,_,_,Routine.seq_runs 0 actual (Routine.seq_runs 0 (NavigationPartition.select.sound 0 prep).1 run),done⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
