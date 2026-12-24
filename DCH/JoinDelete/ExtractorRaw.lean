module

public import DCH.JoinDelete.ExtractorRepublish
import Mathlib.Tactic

/-! The first funded visit through either side of a fork, including physical publication and installation of every returned locator. The precondition describes caller rows before the parent edit. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {live : Point → Bool} {pre post : List Cell} {pivot : Cell} {root : ℕ}
  {m n : Mem} {c sibling : Node Cache} {time units : ℕ} {left right : PhysicalStep Cache}
  {childNode below cap : ℕ} {tag : Word} {Q : Bool → Routine 16 9}
  {S T : Finset Point} {k : Storage}

def publishVisit (Q : Bool → Routine 16 9) := Routine.seq 0 (climb Q) publish

theorem raw_runs (side : Bool)
    (separate : Disjoint c.store sibling.store)
    (order : UpperChain (c.store∪sibling.store)=pre.map Cell.point++pivot.point::post.map Cell.point)
    (owns : pivot.point∈c.store)
    (r0 : m.reg 0=.ptr (D.base pivot.point)) (r2 : m.reg 2=.ptr pivot.addr) (size : m.size≤cap)
    (handle : FingerTree.Code.read m.heap pivot.addr 3=some (.ptr (loc.locate pivot.point)))
    (test : FingerTree.Code.read m.heap (loc.locate pivot.point) 3=some tag) (select_ : tag=.nil ↔ side=true)
    (childNodeAt : FingerTree.Code.read m.heap below 2=some (.ptr childNode))
    (belowAt : FingerTree.Code.read m.heap pivot.addr 5=some (.ptr below))
    (first : Handle.firstPass (inputsAt side c.store sibling.store)≤s.reserve)
    (child : Descent (Q side) (sideStep side left right) D live (Level D live root childNode m.heap pre post pivot c.store sibling.store) cap m.heap ⟨c,time,units⟩ pivot.point
      childNode below pivot.addr dir s (inputsAt side c.store sibling.store) loc) :
    let a : TraversalState Cache := ⟨forkAt side c sibling s loc,time,units⟩
    ∃ n b ticks, (publishVisit Q).Runs m n ticks (cap+3*c.store.card+sibling.store.card) ∧
      ForkPath.clock a≤ForkPath.clock b ∧
      ticks+36*(newlyVisible a.store b.store).length+100≤ForkPath.clock b-ForkPath.clock a ∧
      PublishedAt (PathRun publicOps left right) D live root pre post pivot a b n ∧
      (∃ (t : TraversalState Cache) (ans : CallResult Cache) (next : LocatorTable) (u v : Local)
          (xs : List Cell) (slots : Point → List ℕ),
        let L := newlyVisible c.store t.store
        b=⟨forkAt side t.tree sibling ans.state next,t.mergerTime+ans.time,t.mergerUnits+(1+L.length+ans.output.length)⟩ ∧
        sideStep side left right ⟨c,time,units⟩ pivot.point t L ∧ Removal live c.store t.store pivot.point ∧
        Response Zig.algorithm D dir u v s (inputsAt side c.store sibling.store) loc side pivot.point L ans next ∧
        Paired D dir n.heap ans.state (inputsAt side t.store sibling.store) next ∧
        External n.heap dir (inputsAt side t.store sibling.store) root ∧
        Observed m.heap n.heap root childNode c.store sibling.store dir (inputsAt side c.store sibling.store) ∧
        xs.map Cell.point=newlyVisible a.store b.store ∧
        (∀x∈xs,x.base=D.base x.point ∧ FingerTree.Code.read n.heap x.addr 3=some (.ptr (next.locate x.point))) ∧
        (∀x∈xs,LocatorStack.After n.heap slots root x)) ∧
      Replaced (fun h dir => Paired D dir h) D side sibling dir root pre post pivot a b n.heap := by
  dsimp only
  let a : TraversalState Cache := ⟨forkAt side c sibling s loc,time,units⟩
  have hit : pivot.point∈UpperChain (c.store∪sibling.store) := by rw [order];simp
  obtain ⟨z,t,ans,loc',_,mon,step,del,_,slotOut,resident,localStep,⟨u,v,eq,edit,ret,guard,frame,localDel⟩,ticks,run,budget⟩ :=
    descend m side left right c sibling time units s loc pivot.point childNode below pivot.addr dir tag
      separate hit owns r0 r2 size handle test select_ childNodeAt belowAt first (fun _ a => a.inputs) child
  let b : TraversalState Cache := ⟨forkAt side t.tree sibling ans.state loc',t.mergerTime+ans.time,
    t.mergerUnits+(1+(newlyVisible c.store t.store).length+ans.output.length)⟩
  have state : b.store=t.store∪sibling.store := forkAt_store ..
  have old : a.store=c.store∪sibling.store := forkAt_store ..
  let L := newlyVisible a.store (t.store∪sibling.store)
  obtain ⟨caller,inc,away,prior,headFree⟩ := frame.frame
  have changed := (localDel.legal_call side hit owns).2
  have safe (i) (hi : i∈caller.keys) : i∈u.heap.keys := by
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi))
    exact Finmap.mem_of_lookup_eq_some (inc i row lk)
  have free (i) (hi : i∈caller.keys) : External z.heap dir (inputsAt side t.store sibling.store) i := by
    rw [←eq,←changed]
    exact guard.2.2 i (safe i hi) (away i hi)
  have carried : Transfer D z.heap L (z.reg 0) loc'
      (fun k => Extends caller k ∧ Paired D dir k ans.state (inputsAt side t.store sibling.store) loc') := by
    have packet := handoff edit guard
    rw [eq,ret,changed,Inputs.report,inputsAt_visible,inputsAt_visible] at packet
    obtain ⟨k,xs,⟨stored,fixed⟩,ext,hd,ch,pts,bases,fresh⟩ := packet.contents
    refine ⟨k,xs,⟨?_,stored⟩,ext,hd,ch,?_,bases,fresh⟩
    · intro i row lk
      have live := Finmap.mem_of_lookup_eq_some lk
      exact (fixed i (safe i live) (away i live)).trans (inc i row lk)
    · simpa only [L,old,newlyVisible] using pts
  have remembered : LevelFrame caller D live L root pre post pivot := by
    have subset := del.subset
    change t.store∪sibling.store⊆a.store at subset
    rw [old] at subset
    suffices LevelFrame caller D live (newlyVisible (c.store∪sibling.store) (t.store∪sibling.store)) root pre post pivot by
      simpa only [L,old] using this
    have hidden (p) (hp : p∈newlyVisible (c.store∪sibling.store) (t.store∪sibling.store)) :
        p∈((c.store∪sibling.store) \ vertexFinset (c.store∪sibling.store)).toList := by
      obtain ⟨vis,no⟩ := List.mem_filter.mp hp
      exact Finset.mem_toList.mpr (Finset.mem_sdiff.mpr
        ⟨subset (upperVertices_subset _ (mem_upperChain.mp vis)),fun h =>
          of_decide_eq_true no (mem_upperChain.mpr (mem_vertexFinset.mp h))⟩)
    exact ⟨prior.thread,prior.owner,prior.base,prior.bottom,prior.count,
      fun q hq => prior.lower _ (hidden q hq),fun q hq => prior.marked _ (hidden q hq)⟩
  have distinct : L.Nodup := List.Nodup.filter _ ((upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e))
  have absent : pivot.point∉L := fun present => (of_decide_eq_true (List.mem_filter.mp present).2)
    (old ▸ hit)
  obtain ⟨n,xs,slots,pub_,_,thread,pts,first,refs,span,guard_,retired,header,pred,count,detached,installed,firstHead,original,⟨k,held,kept,fresh⟩,
    payload,counts,leftField,rightField,unchanged,elsewhere⟩ :=
    publish_preserving z L root pre post pivot slotOut distinct absent carried remembered
  obtain ⟨saved,protected_⟩ := republish held kept free fresh payload unchanged
  have used : root∈caller.keys := Finmap.mem_of_lookup_eq_some (fetch remembered.count).choose_spec.1
  have sameRow (i) (live : i∈u.heap.keys) (ext : External u.heap dir (inputsAt side c.store sibling.store) i) :
      z.heap.lookup i=u.heap.lookup i := by rw [←eq];exact guard.1 _ live ext
  have atRoot (f) : FingerTree.Code.read z.heap root f=FingerTree.Code.read u.heap root f := by
    simp [FingerTree.Code.read,sameRow _ (safe _ used) (away _ used)]
  have heldCount (i) (w : Word) (read_ : FingerTree.Code.read u.heap i 2=some w)
      (sep : i≠root) (ex : External u.heap dir (inputsAt side c.store sibling.store) i) :
      FingerTree.Code.read n.heap i 2=some w := by
    have exists_ := Finmap.mem_of_lookup_eq_some (fetch read_).choose_spec.1
    have no : i∉xs.map Cell.addr := guard.2.1 xs (ret.trans firstHead) (eq.symm ▸ original) i exists_ ex
    rw [counts i sep no]
    simpa only [FingerTree.Code.read,sameRow i exists_ ex] using read_
  have rightMatch : FingerTree.Code.read n.heap root 4=FingerTree.Code.read z.heap root 4 := by
    apply rightField
    intro q hq
    have sub : t.store∪sibling.store⊆a.store := del.subset
    obtain ⟨yes,no⟩ := List.mem_filter.mp hq
    apply headFree
    rw [←old]
    exact Finset.mem_sdiff.mpr ⟨sub (upperVertices_subset _ (mem_upperChain.mp yes)),
      fun h => of_decide_eq_true no (mem_upperChain.mpr (mem_vertexFinset.mp h))⟩
  have measures := frame.measured
  have observed : Observed m.heap n.heap root childNode c.store sibling.store dir
      (inputsAt side c.store sibling.store) :=
    ⟨heldCount _ _ measures.count measures.ne measures.free,fun i before =>
      let after := measures.sibling i before
      ⟨leftField.trans ((atRoot 3).trans after.left),rightMatch.trans ((atRoot 4).trans after.right),
        heldCount _ _ after.count after.different after.external⟩⟩
  have ordered := del.splice (by simpa only [a,TraversalState.store,forkAt_store] using order)
  have lengthB : (UpperChain b.store).length=pre.length+post.length+L.length := by
    rw [state,ordered];simp [L,a,TraversalState.store,forkAt_store];omega
  have exactCount : FingerTree.Code.read n.heap root 2=some (.scalar (UpperChain b.store).length) := lengthB ▸ count
  have joined := Routine.seq_runs 0 run pub_
  refine ⟨n,b,_,joined.mono le_rfl (max_le le_rfl run.output_size),mon,?_,?_,⟨t,ans,loc',u,v,xs,slots,rfl,localStep,localDel,edit,
    saved,protected_ root used,observed,state ▸ pts,refs,installed⟩,?_⟩
  · change ticks+1+(56*L.length+78)+36*(newlyVisible a.store b.store).length+100≤_
    change ticks+92*L.length+180≤ForkPath.clock b-ForkPath.clock a at budget
    rw [state];change ticks+1+(56*L.length+78)+36*L.length+100≤ForkPath.clock b-ForkPath.clock a;omega
  · refine ⟨?_,state ▸ del,?_,guard_,retired,header,exactCount,detached,pred,xs,thread,?_,first,fun q h => (refs q h).1⟩
    · simpa only [state] using step
    · simpa only [state] using span
    · simpa only [state] using pts
  · exact ⟨t.tree,ans.state,loc',z.heap,xs,slots,rfl,resident,thread,state ▸ pts,refs,exactCount,installed,elsewhere⟩


end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
