module

public import DCH.Hull.ChartBucketRisePublish
public import DCH.Parametric.NavigationPartition
import Mathlib.Tactic

/-! Physical split at a chosen cell. The complete linked child rows of
both halves remain accessible outside both writable routing arenas. -/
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
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open NavigationBuildMachine (Bounds)
open NavigationCommit (core)
variable {α : Type} {addr slot_ : α→ℕ} {tag : Point→ℕ}
    {xx yy : Sentinels.Symbolic.RecordKeys.Item α}

open NavigationPublishSplit (Published work footprint)
open NavigationSpliceRepack (projected hide)
open Incremental.ResidentBase (Image emptyImage)
open Shield (More marker Visible)
open NavigationCommit (higher)
open BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open NavigationChildren (start RowsAt)
open NavigationPublishSplit (Mem Code)

open NavigationPartition (separated packable)

theorem Twins.restrict {r d a q e b : ℕ} {v n ol nl or_ nr sl sr wl wr}
    (out : Twins addr slot_ fb tag h k A r d a q e b v n ol nl or_ nr sl sr wl wr)
    (link : Preserves source h) :
    Twins addr slot_ fb tag source k A r d a q e b v n ol nl or_ nr sl sr wl wr := by
  refine {out with keep := fun _ _ rd => out.keep _ _ (link _ _ rd), fresh := ?_}
  intro j hit
  obtain ⟨none,other⟩ := out.fresh j hit
  refine ⟨fun mem => ?_,other⟩
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp mem
  exact none (Finmap.mem_of_lookup_eq_some (link _ _ rd))

theorem partition_runs {α : Type} (child slot : α→ℕ) (s : NavigationPublishSplit.Mem) (r d a : ℕ)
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
    (safe : A⊆(spare (externalHeap s.heap (pre++c::tail)) r d a ord nav).keys) :
    let sl := (Sentinels.Symbolic.RecordKeys.Store.pack fallbackL left (pre.length+1)).ret
    let sr := (Sentinels.Symbolic.RecordKeys.Store.pack fallbackR right arityR).ret
    let Nl := NavigationTraversal.count sl.dir
    let Nr := NavigationTraversal.count sr.dir
    ∃ t q e b ol nl or_ nr,NavigationPartition.program.Runs s t (6*pre.length+4*(ord.length+nav.length)+NavigationPublishSplit.work left.length Nl+NavigationPublishSplit.work right.length Nr+196)
        (s.size+17+footprint left.length Nl+footprint right.length Nr) ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧ q≠r ∧
      Twins child slot fb tag (spare (externalHeap s.heap (pre++c::tail)) r d a ord nav) t.heap A
        r d a q e b v n ol nl or_ nr sl sr (NavigationChildren.start (pre++[c])) (NavigationChildren.start tail) ∧
      Spine t.heap (pre++[c]) ∧ Spine t.heap tail ∧
      (∀j∈cells (pre++c::tail),j∈(spare (spare t.heap q e b or_ nr) r d a ol nl).keys) ∧
      ol.length≤1+12*left.length ∧ or_.length≤1+12*right.length ∧ nl.length≤4+6*Nl ∧ nr.length≤4+6*Nr ∧
      t.size+ord.length+nav.length=s.size+4+ol.length+nl.length+or_.length+nr.length ∧
      higher t.heap r=higher s.heap r ∧ marker t.heap d=marker s.heap d := by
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
  have bridge : Preserves (spare (externalHeap s.heap cs) r d a ord nav) (spare z.heap r d a ord nav) := by
    rw [←rest]
    exact use_spare (localKept z.heap (cells cs))
  have safe' : A⊆(spare z.heap r d a ord nav).keys := by
    intro j mem
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (safe mem)
    exact Finmap.mem_of_lookup_eq_some (bridge _ _ rd)
  have keep : Kept (NavigationPublishSplit.available (externalHeap s.heap cs) r d a ord (More A nav))
      (NavigationPublishSplit.available z.heap r d a ord (More A nav)) := by
    rw [←protected_project,←protected_project]
    exact projected (hide bridge A.toList)
  have splitCells : cells cs=cells ls++cells tail := by simp [cs,ls,cells,List.append_assoc]
  have apart (i) (hit : i∈cells cs) : i∉r::d::a::More A nav ∧ i∉ord := by
    obtain ⟨free,off⟩ := old i hit
    have outside : i∉A := by
      intro mem
      obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (safe mem)
      exact NavigationSpliceRepack.no_alias
        (Finmap.mem_of_lookup_eq_some (spare_kept _ _ _ _ _ _ _ _ rd)) hit
    exact ⟨fun mem => (List.mem_append.mp (show i∈(r::d::a::nav)++A.toList from mem)).elim
      free (fun m => outside (Finset.mem_toList.mp m)),off⟩
  have leftFree (i) (mem : i∈cells ls) := apart i (splitCells ▸ List.mem_append_left _ mem)
  have rightFree (i) (mem : i∈cells tail) := apart i (splitCells ▸ List.mem_append_right _ mem)
  have lf := packable child ls r d a ord (More A nav) left lhs.chain leftFree (leftRefs.imp (fun _ _ h => h.mono keep))
  have rf := packable child tail r d a ord (More A nav) right rhs.chain rightFree (rightRefs.imp (fun _ _ h => h.mono keep))
  obtain ⟨t,q,e,b,ol,nl,or_,nr,pub,one,two,lp,rp,distinct,both,os,os',ns,ns',sz,high,term⟩ :=
    publish_runs child slot z r d a fallbackL fallbackR left right (pre.length+1) arityR ord nav
      full_ ⟨_,dx,list.trans leftHd⟩ destM rfl rfl rfl rc ln rn (ltip.mono keep) (rtip.mono keep) lf rf
      (fun e mem => (bounds e (List.mem_append_left _ mem)).mono keep) (fun e mem => (bounds e (List.mem_append_right _ mem)).mono keep) safe'
  have access (i) (mem : i∈cells cs) (alive : i∈x.heap.keys) :
      (spare (spare t.heap q e b or_ nr) r d a ol nl).lookup i=x.heap.lookup i := by
    obtain ⟨raw,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp alive)
    obtain ⟨sep,none⟩ := old _ mem
    have zrd : z.heap.lookup i=some raw := rd
    exact (both.keep i raw (by simp [spare,Arena.clearedRows_lookup,sep,none,zrd])).trans rd.symm
  have stable (b' : Cell) (mem : b'.address∈cells cs) (alive : b'.address∈x.heap.keys) :
      t.heap.lookup b'.address=x.heap.lookup b'.address := by
    obtain ⟨raw,rd⟩ := Finmap.mem_iff.mp alive
    have seen := (access _ mem alive).trans rd
    exact (spare_kept t.heap q e b or_ nr _ _ (spare_kept _ r d a ol nl _ _ seen)).trans rd.symm
  have spL : Spine t.heap ls := ⟨lhs.unique,lhs.chain.move (fun z m => stable z (splitCells ▸ List.mem_append_left _ (List.mem_map_of_mem m)) (lhs.chain.live m))⟩
  have spR : Spine t.heap tail := ⟨rhs.unique,rhs.chain.move (fun z m => stable z (splitCells ▸ List.mem_append_right _ (List.mem_map_of_mem m)) (rhs.chain.live m))⟩
  have all_ := Routine.seq_runs 0 actual (Routine.seq_runs 0 (NavigationPartition.select.sound 0 prep).1 pub)
  have zs : z.size=s.size := ms
  refine ⟨t,q,e,b,ol,nl,or_,nr,all_.mono ?_ ?_,one,two,lp,rp,distinct,both.restrict bridge,spL,spR,?_,
    os,os',ns,ns',zs ▸ sz,?_,?_⟩
  · change 6*pre.length+24+1+(6+1+(4*(ord.length+nav.length)+_+_+164))≤_;omega
  · change max s.size (max z.size (z.size+17+_+_))≤_;rw [zs];omega
  · intro i hi
    have here : i∈x.heap.keys := by
      rw [splitCells] at hi
      rcases List.mem_append.mp hi with mem|mem
      · obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
        exact lhs.chain.live hit
      · obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
        exact rhs.chain.live hit
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp here
    exact Finmap.mem_of_lookup_eq_some ((access i hi here).trans rd)
  · have ne : r≠c.address := fun eq => nc (by simp [eq])
    exact high.trans (congrArg (Option.map (Arena.linkFields (F:=4))) (frame r ne))
  · exact term.trans (congrArg (Option.map (fun w : Fin 6 → Word => w 2)) (frame d nd))

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
