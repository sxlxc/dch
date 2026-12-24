module

public import DCH.JoinDelete.ForkPublish
import Mathlib.Tactic

/-! The linked raw fork deletion, including installation of the reported
level interval. Its instruction charge leaves the credits needed to clean
the new interval and copy the eventual live answer for the next merger. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

def rawProgram (Q : Bool→Routine 16 9) (M : Bool→Routine 10 9) : Routine 16 9 :=
  .seq 0 (program Q M) publish

/-- Opening a represented fork for a visible removal. The callee is the
strictly smaller subtree selected by its handle. The parent thread and
stable flags are protected by the resident merger's caller frame. -/
structure Site {σ} (Q : Bool→Routine 16 9) (left right : PhysicalStep σ) (d : Directory) (live : Point→Bool)
    (rep : Storage→ℕ→σ→Inputs→LocatorTable→Prop) (cap : ℕ) (m : Mem) (side : Bool)
    (c sibling : Node σ) (time units : ℕ) (cache : σ) (loc : LocatorTable) (v : Cell)
    (node childNode below dir : ℕ) (pre post : List Cell) (tag : Word) : Prop where
  separate : Disjoint c.store sibling.store
  order : UpperChain (c.store∪sibling.store)=pre.map Cell.point++v.point::post.map Cell.point
  owns : v.point∈c.store
  base : m.reg 0=.ptr (d.base v.point)
  root : m.reg 1=.ptr node
  slot : m.reg 2=.ptr v.addr
  size : m.size≤cap
  handle : FingerTree.Code.read m.heap v.addr 3=some (.ptr (loc.locate v.point))
  test : FingerTree.Code.read m.heap (loc.locate v.point) 3=some tag
  select_ : tag=.nil ↔ side=true
  atChild : FingerTree.Code.read m.heap node (SharedHandle.side side)=some (.ptr childNode)
  down : FingerTree.Code.read m.heap v.addr 5=some (.ptr below)
  child : Descent (Q side) (sideStep side left right) d live rep cap m.heap ⟨c,time,units⟩ v.point
    childNode below v.addr dir cache (inputsAt side c.store sibling.store) loc
  frame : ∀ t : TraversalState σ, ∀ cache' loc' h, rep h dir cache' (inputsAt side t.store sibling.store) loc' →
    LevelFrame h d live (newlyVisible (c.store∪sibling.store) (t.store∪sibling.store)) node pre post v

structure PublishedAt {σ} (step : PhysicalStep σ) (d : Directory) (live : Point→Bool)
    (node : ℕ) (pre post : List Cell) (v : Cell) (a b : TraversalState σ) (n : Mem) : Prop where
  step_ : step a v.point b (newlyVisible a.store b.store)
  removed : Removal live a.store b.store v.point
  span : TombstoneFlush.Span n.heap d live node (ptr (headAddr post)) (newlyVisible a.store b.store) (n.reg 0)
  guard_ : n.reg 3=ptr (headAddr post)
  retired : n.reg 6=.ptr v.addr
  root : n.reg 9=.ptr node
  count : FingerTree.Code.read n.heap node 2=some (.scalar (UpperChain b.store).length)
  detached : Detached d n.heap v.point v.addr
  predecessor : FingerTree.Code.read n.heap v.addr 8=some (ptr (lastAddr pre))
  level : ∃ xs,Thread n.heap node (pre++xs++post) ∧ xs.map Cell.point=newlyVisible a.store b.store ∧
    n.reg 0=firstWord xs (headAddr post) ∧
    ∀ c∈xs,c.base=d.base c.point

/-- Heap information for assembling the new resident forest. Only level
rows in the edited list or its freshly transferred packet can differ
from the already updated merger and smaller child. -/
def Replaced {σ} (rep : Storage→ℕ→σ→Inputs→LocatorTable→Prop) (d : Directory)
    (side : Bool) (sibling : Node σ) (dir node : ℕ) (pre post : List Cell) (v : Cell)
    (a b : TraversalState σ) (k : Storage) :=
  ∃ t cache loc h xs slots, b.tree=forkAt side t sibling cache loc ∧
    rep h dir cache (inputsAt side t.store sibling.store) loc ∧
    Thread k node (pre++xs++post) ∧ xs.map Cell.point=newlyVisible a.store b.store ∧
    (∀ c∈xs,c.base=d.base c.point ∧ FingerTree.Code.read k c.addr 3=some (.ptr (loc.locate c.point))) ∧
    FingerTree.Code.read k node 2=some (.scalar (UpperChain b.store).length) ∧
    (∀ c∈xs,LocatorStack.After k slots node c) ∧
    (∀ i,i∉node::(pre++v::post).map Cell.addr → (∀ c∈xs,i∉LocatorStack.region slots c) → ∀ f,
      FingerTree.Code.read k i f=FingerTree.Code.read h i f)

theorem rawProgram_runs {σ Q M} {ops : Operations σ} {left right d live rep cap}
    (native : Replace M ops d rep cap) {m side c sibling time units cache loc v node childNode below dir pre post tag}
    (site : Site Q left right d live rep cap m side c sibling time units cache loc v node childNode below dir pre post tag) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ n b ticks, (rawProgram Q M).Runs m n ticks cap ∧ clock a≤clock b ∧
      ticks+36*(newlyVisible a.store b.store).length+100≤clock b-clock a ∧
      PublishedAt (PathRun ops left right) d live node pre post v a b n ∧
      Replaced rep d side sibling dir node pre post v a b n.heap := by
  dsimp only
  let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
  have hit : v.point∈UpperChain (c.store∪sibling.store) := by rw [site.order];simp
  obtain ⟨z,t,ans,loc',_,mon,step,del,packet,slot,resident,ticks,run,budget⟩ :=
    program_runs native m side left right c sibling time units cache loc v.point node childNode below v.addr dir tag
      site.separate hit site.owns site.base site.root site.slot site.size site.handle site.test site.select_
      site.atChild site.down site.child
  let b : TraversalState σ := ⟨forkAt side t.tree sibling ans.state loc',t.mergerTime+ans.time,
    t.mergerUnits+(1+(newlyVisible c.store t.store).length+ans.output.length)⟩
  have state : b.store=t.store∪sibling.store := forkAt_store ..
  have old : a.store=c.store∪sibling.store := forkAt_store ..
  let L := newlyVisible a.store (t.store∪sibling.store)
  have remembered (h : Storage) (ok : rep h dir ans.state (inputsAt side t.store sibling.store) loc') :
      LevelFrame h d live L node pre post v := by
    simpa only [L,old] using site.frame t ans.state loc' h ok
  have distinct : L.Nodup := List.Nodup.filter _ ((upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e))
  have absent : v.point∉L := fun present => (of_decide_eq_true (List.mem_filter.mp present).2)
    (old ▸ hit)
  obtain ⟨n,xs,slots,pub_,_,thread,pts,first,refs,span,guard_,retired,root,pred,count,detached,installed,elsewhere⟩ :=
    publish_runs z L node pre post v slot distinct absent packet remembered
  have ordered := del.splice (by simpa only [a,TraversalState.store,forkAt_store] using site.order)
  have lengthB : (UpperChain b.store).length=pre.length+post.length+L.length := by
    rw [state,ordered];simp [L,a,TraversalState.store,forkAt_store];omega
  have exactCount : FingerTree.Code.read n.heap node 2=some (.scalar (UpperChain b.store).length) := lengthB ▸ count
  have joined := Routine.seq_runs 0 run pub_
  refine ⟨n,b,_,joined.mono le_rfl (max_le le_rfl run.output_size),mon,?_,?_,?_⟩
  · change ticks+1+(56*L.length+78)+36*(newlyVisible a.store b.store).length+100≤_
    change ticks+92*L.length+180≤clock b-clock a at budget
    rw [state];change ticks+1+(56*L.length+78)+36*L.length+100≤clock b-clock a;omega
  · refine ⟨?_,state ▸ del,?_,guard_,retired,root,exactCount,detached,pred,xs,thread,?_,first,fun q h => (refs q h).1⟩
    · simpa only [state] using step
    · simpa only [state] using span
    · simpa only [state] using pts
  · exact ⟨t.tree,ans.state,loc',z.heap,xs,slots,rfl,resident,thread,state ▸ pts,refs,exactCount,installed,elsewhere⟩

end DCH.JoinDelete.Physical.ForkPath
