module

public import DCH.JoinDelete.ForkUnwind
import Mathlib.Tactic

/-! One physical bottom-up deletion through an arbitrary Join–Delete fork.
The active side is read from the published merger handle. A downward
occurrence link selects the child's slot. Its return link identifies the
parent slot even when recursive child operations have used every register. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode
open SourceSplice (ptr)
open SharedHandle.Alignment (locate)
open ExtractorMove (Mem Local Code)
open Finset
open scoped Classical

/-- A result packet carries stable caller bases in field zero. -/
structure Packet (d : Directory) (h : Storage) (xs : List Point) (w : Word) : Prop where
  contents : ∃ cells : List Cell, w=head cells ∧ Chain h 1 cells ∧
    cells.map Cell.point=xs ∧ ∀ c∈cells,c.base=d.base c.point

/-- Physical ownership of a transferred output. Removing its shell spine
leaves the resident merger and caller frame. Every shell contains both its
stable point base and the locator returned for that point. -/
structure Transfer (d : Directory) (h : Storage) (xs : List Point) (w : Word)
    (loc : LocatorTable) (resident : Storage→Prop) : Prop where
  contents : ∃ retained cells, resident retained ∧ Extends retained h ∧ w=head cells ∧ Chain h 1 cells ∧
    cells.map Cell.point=xs ∧ (∀ c∈cells,c.base=d.base c.point ∧
      FingerTree.Code.read h c.addr 3=some (.ptr (loc.locate c.point))) ∧
    (∀ i∈cells.map Cell.addr,i∉retained.keys)

theorem Transfer.packet {d h xs w loc resident} (t : Transfer d h xs w loc resident) : Packet d h xs w := by
  obtain ⟨_,cells,_,_,hd,ch,pts,refs,_⟩ := t.contents
  exact ⟨cells,hd,ch,pts,fun c hc => (refs c hc).1⟩

/-- The only merger call used below is one public Replace on the supplied
side and stable locator. The postcondition includes the new resident
representation and its physical output packet. -/
def Replace (M : Bool→Routine 10 9) (ops : Operations σ) (d : Directory)
    (rep : Storage→ℕ→σ→Inputs→LocatorTable→Prop) (cap : ℕ) :=
  ∀ (s : Local) (dir : ℕ) (cache : σ) (I : Inputs) (loc : LocatorTable) (side : Bool) (p : Point) (L : List Point),
    rep s.heap dir cache I loc → LegalReplace I side p L → s.size≤cap →
    s.reg 0=.ptr (loc.locate p) → Packet d s.heap L (s.reg 1) → s.reg 9=.ptr dir →
    ∃ (n : Local) (ans : CallResult σ) (loc' : LocatorTable),
      (M side).Runs s n (ans.time+7*ans.output.length+6) cap ∧ ops.replace cache side (loc.locate p) L ans ∧
      rep n.heap dir ans.state (I.replace side p L) loc' ∧
      ans.output.map (ops.read ans.state)=(I.report (I.replace side p L)).map some ∧
      Transfer d n.heap (I.report (I.replace side p L)) (n.reg 0) loc'
        (fun k => rep k dir ans.state (I.replace side p L) loc')

/-- The physical public API returns locators, each pointing to its stable
caller base. The finite rows carrying these locators belong to the caller. -/
def RawReplace (M : Bool→Routine 10 9) (ops : Operations σ) (d : Directory)
    (rep : Storage→ℕ→σ→Inputs→LocatorTable→Prop) (cap : ℕ) :=
  ∀ (s : Local) (dir : ℕ) (cache : σ) (I : Inputs) (loc : LocatorTable) (side : Bool) (p : Point) (L : List Point),
    rep s.heap dir cache I loc → LegalReplace I side p L → s.size≤cap →
    s.reg 0=.ptr (loc.locate p) → Packet d s.heap L (s.reg 1) → s.reg 9=.ptr dir →
    let newI := I.replace side p L
    let report := I.report newI
    ∃ (n : Local) (ans : CallResult σ) (loc' : LocatorTable) (nodes : List ℕ) (retained : Storage),
      (M side).Runs s n ans.time cap ∧ ops.replace cache side (loc.locate p) L ans ∧
      rep retained dir ans.state newI loc' ∧ ans.output=report.map loc'.locate ∧
      ans.output.map (ops.read ans.state)=report.map some ∧
      Nodes SharedHandle.Creation.program n.heap (n.reg 2) nodes ans.output ∧ nodes.Nodup ∧
      (∀ a,retained.lookup a=if a∈nodes then none else n.heap.lookup a) ∧
      (∀ q∈report,FingerTree.Code.read retained (loc'.locate q) 0=some (.ptr (d.base q)) ∧
        ∃ r,retained.lookup (d.base q)=some r ∧ r 0=.scalar q.1 ∧ r 1=.scalar q.2)

def adapt (M : Bool→Routine 10 9) (side : Bool) : Routine 10 9 := .seq 0 (M side) MergerOutput.adapter

/-- Convert the public merger return into the next level's input by using
the transferred cells. The adapter adds no live rows. -/
theorem adapt_replace {M} {ops : Operations σ} {d rep cap} (raw : RawReplace M ops d rep cap)
    (frame : ∀ {h k dir cache I loc}, Extends h k → rep h dir cache I loc → rep k dir cache I loc) :
    Replace (adapt M) ops d rep cap := by
  intro s dir cache I loc side p L ok legal size handle packet root
  obtain ⟨n,ans,loc',ns,retained,call,abstract,rep',names,readout,rows,unique,erased,valid⟩ :=
    raw s dir cache I loc side p L ok legal size handle packet root
  rw [names] at rows
  obtain ⟨z,xs,convert,ext,_,hd,ch,pts,refs,ids⟩ :=
    MergerOutput.adapter_runs n retained d _ _ ns rows unique erased valid
  have len := congrArg List.length names
  simp only [List.length_map] at len
  refine ⟨z,ans,loc',(Routine.seq_runs 0 call convert).mono (by omega) (max_le le_rfl call.output_size),
    abstract,frame ext rep',readout,⟨retained,xs,rep',ext,hd,ch,pts,refs,?_⟩⟩
  intro i hi live
  rw [ids] at hi
  simpa [erased i,hi] using Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live)

/-- Left-link emptiness in the real shared handle is exactly the source
direction when the two forest subtrees are disjoint. -/
theorem direction {m : Memory} {dir l r A B es} {side : Bool} {S T : Finset Point} {p : Point}
    (ready : SharedHandle.Creation.Ready m (inputsAt side S T) dir l r A B es)
    (separate : Disjoint S T) (visible : p∈UpperChain S) :
    ∃ tag, FingerTree.Code.read m.heap (locate es p) 3=some tag ∧ (tag=.nil ↔ side=true) := by
  have present : p∈(inputsAt side S T).side side := by cases side <;> exact visible
  obtain ⟨v,hv,rfl⟩ := ready.find present
  obtain ⟨e,he,oc,pt,at_⟩ := ready.members hv
  obtain ⟨base,valid⟩ := (ready.refs e he).1
  rw [at_]
  refine ⟨_,valid.shell false,?_⟩
  cases side with
  | false => simp [oc,ptr]
  | true =>
    have absent : e.group.owners.atSide false=none := by
      cases old : e.group.owners.atSide false with
      | none => rfl
      | some q =>
        have inT : q∈A := by
          have eq : es.filterMap (fun y => y.group.owners.atSide false)=A := ready.side false
          rw [←eq]; exact List.mem_filterMap.mpr ⟨e,he,old⟩
        have pt' := (valid.rows false q old).1.trans pt.symm
        have atT : q.point∈UpperChain T := by
          have eq : A.map Cell.point=UpperChain T := ready.left
          rw [←eq];exact List.mem_map_of_mem inT
        exact False.elim ((Finset.disjoint_left.mp separate (upperVertices_subset _ (mem_upperChain.mp visible)))
          (pt' ▸ upperVertices_subset _ (mem_upperChain.mp atT)))
    simp [absent,ptr]

def probe : Code := ops [.read 2 3 5,.read 5 3 5,.assignment (.clear 4)]
def down (side : Bool) : Code := ops [.read 1 (SharedHandle.side side) 1,.read 2 5 2]
def up : Code := ops [.read 2 4 10,.assignment (.copy 0 1),.read 10 3 0,.read 0 8 9]
def resume_ : Code := assign (.copy 10 2)
def branch (side : Bool) (Q : Bool→Routine 16 9) (M : Bool→Routine 10 9) : Routine 16 9 :=
  .seq 0 ((down side).code 0) (.seq 0 (Q side) (.seq 0 (up.code 0) (.seq 0 unwind (.seq 0 ((M side).bank 6) (resume_.code 0)))))
def program (Q : Bool→Routine 16 9) (M : Bool→Routine 10 9) : Routine 16 9 :=
  .seq 0 (probe.code 0) (.branch (.equal 5 4) (branch true Q M) (branch false Q M))

/-- Native merger instructions and bounded work on each input/output locator. -/
abbrev unitCost : ℕ := 1024

def clock (s : TraversalState σ) := s.mergerTime+unitCost*s.mergerUnits

/-- The child's call is on a strictly smaller tree. It leaves the parent
merger and the two continuation links readable, and returns the exact
cleaned replacement packet and the retired child's slot. -/
def Descent (Q : Routine 16 9) (step : PhysicalStep σ) (d : Directory) (live : Point→Bool)
    (rep : Storage→ℕ→σ→Inputs→LocatorTable→Prop) (cap : ℕ) (h : Storage) (start : TraversalState σ)
    (p : Point) (childNode below slot dir : ℕ) (cache : σ) (I : Inputs) (loc : LocatorTable) :=
  ∀ (s : Mem), s.heap=h → s.reg 0=.ptr (d.base p) → s.reg 1=.ptr childNode →
    s.reg 2=.ptr below → p∈UpperChain start.store → s.size≤cap →
    ∃ (n : Mem) (t : TraversalState σ),
      Q.Runs s n (clock t-clock start) cap ∧ clock start≤clock t ∧ step start p t (newlyVisible start.store t.store) ∧ Removal live start.store t.store p ∧
      Packet d n.heap (newlyVisible start.store t.store) (n.reg 0) ∧ n.reg 2=.ptr below ∧
      FingerTree.Code.read n.heap below 4=some (.ptr slot) ∧
      FingerTree.Code.read n.heap slot 3=some (.ptr (loc.locate p)) ∧
      FingerTree.Code.read n.heap (loc.locate p) 8=some (.ptr dir) ∧ Detached d n.heap p below ∧
      rep (unwound n.heap slot below) dir cache I loc

/-- Program-level fork descent, return and parent replacement. Both branches
use the same sixteen registers at every depth. Only a lower-subtree call
and the single public merger operation are supplied by the caller. -/
theorem program_runs {Q M} {ops : Operations σ} {d live rep cap} (native : Replace M ops d rep cap)
    (m : Mem) (side : Bool) (left right : PhysicalStep σ) (c sibling : Node σ)
    (time units : ℕ) (cache : σ) (loc : LocatorTable) (p : Point)
    (node childNode below slot dir : ℕ) (tag : Word)
    (separate : Disjoint c.store sibling.store) (hit : p∈UpperChain (c.store∪sibling.store)) (owns : p∈c.store)
    (r0 : m.reg 0=.ptr (d.base p)) (r1 : m.reg 1=.ptr node) (r2 : m.reg 2=.ptr slot) (size : m.size≤cap)
    (handle : FingerTree.Code.read m.heap slot 3=some (.ptr (loc.locate p)))
    (test : FingerTree.Code.read m.heap (loc.locate p) 3=some tag) (select_ : tag=.nil ↔ side=true)
    (childNodeAt : FingerTree.Code.read m.heap node (SharedHandle.side side)=some (.ptr childNode))
    (belowAt : FingerTree.Code.read m.heap slot 5=some (.ptr below))
    (child : Descent (Q side) (sideStep side left right) d live rep cap m.heap ⟨c,time,units⟩ p
      childNode below slot dir cache (inputsAt side c.store sibling.store) loc) :
    let start : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ (n : Mem) (t : TraversalState σ) (ans : CallResult σ) (loc' : LocatorTable),
      let after : TraversalState σ := ⟨forkAt side t.tree sibling ans.state loc',t.mergerTime+ans.time,
        t.mergerUnits+(1+(newlyVisible c.store t.store).length+ans.output.length)⟩
      (program Q M).Runs m n (clock after-clock start) cap ∧ clock start≤clock after ∧
      PathRun ops left right start p
        ⟨forkAt side t.tree sibling ans.state loc',t.mergerTime+ans.time,
          t.mergerUnits+(1+(newlyVisible c.store t.store).length+ans.output.length)⟩
        (newlyVisible start.store (t.store∪sibling.store)) ∧
      Removal live start.store (t.store∪sibling.store) p ∧
      Transfer d n.heap (newlyVisible start.store (t.store∪sibling.store)) (n.reg 0) loc'
        (fun k => rep k dir ans.state (inputsAt side t.store sibling.store) loc') ∧
      n.reg 2=.ptr slot ∧ rep n.heap dir ans.state (inputsAt side t.store sibling.store) loc' ∧
      ∃ ticks, (program Q M).Runs m n ticks cap ∧
        ticks+92*(newlyVisible start.store (t.store∪sibling.store)).length+180≤clock after-clock start := by
  dsimp only
  let z := ((m.put 5 (.ptr (loc.locate p))).put 5 tag).put 4 .nil
  obtain ⟨sr,sl,loc_⟩ := fetch handle
  obtain ⟨hr,hl,tag_⟩ := fetch test
  have init : probe.exec m=some z := by
    simp [probe,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,r2,sl,loc_,hl,tag_,z,Store.put,Function.update]
  have testZ : (Comparison.equal 5 4).target z=some side := by
    cases side <;> simp_all [Comparison.target,z,Store.put,Function.update]
  let u := (z.put 1 (.ptr childNode)).put 2 (.ptr below)
  obtain ⟨cr,cl,node_⟩ := fetch childNodeAt
  have back_ : sr 5=.ptr below := by simpa [FingerTree.Code.read,sl] using belowAt
  have enter : (down side).exec z=some u := by
    simp [down,BridgeCode.ops,Script.exec,Atom.exec,show z.reg 1=.ptr node from r1,show z.reg 2=.ptr slot from r2,
      show z.heap.lookup node=some cr from cl,node_,show z.heap.lookup slot=some sr from sl,back_,u,Store.put,Function.update]
  have visC := mem_upperChain.mpr (mem_vertexFinset.mp
    (visible_in_child subset_union_left owns (mem_vertexFinset.mpr (mem_upperChain.mp hit))))
  obtain ⟨k,t,call,mon,step,del,packet,ret,above,pub_,dir_,removed,mergerRep⟩ :=
    child u rfl r0 (by simp [u,Store.put,Function.update]) (by simp [u,Store.put]) visC size
  let ticks := clock t-clock ⟨c,time,units⟩
  change (Q side).Runs u k ticks cap at call
  let w := (((k.put 10 (.ptr slot)).put 1 (k.reg 0)).put 0 (.ptr (loc.locate p))).put 9 (.ptr dir)
  obtain ⟨br,bl,top⟩ := fetch above
  obtain ⟨pr,pl,hand⟩ := fetch pub_
  obtain ⟨dr,dl,directory⟩ := fetch dir_
  have args : up.exec k=some w := by
    simp [up,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,ret,bl,top,pl,hand,dl,directory,w,Store.put,Function.update]
  have parentLive : slot∈k.heap.keys := Finmap.mem_of_lookup_eq_some pl
  have childLive : below∈k.heap.keys := Finmap.mem_of_lookup_eq_some bl
  let y := popped w slot below
  have r10 : w.reg 10=.ptr slot := by simp [w,Store.put,Function.update]
  obtain ⟨free,sizeY⟩ := unwind_runs w slot below r10 ret parentLive childLive
  have packet' : Packet d y.heap (newlyVisible c.store t.store) (y.reg 1) := by
    obtain ⟨xs,hd,ch,values,bases⟩ := packet.contents
    refine ⟨xs,?_,unwound_chain slot removed ch (fun q hq eq => ?_) parentLive,values,bases⟩
    · change (w.put 3 .nil).reg 1=head xs
      simpa [w,Store.put,Function.update] using hd
    · have exposed : q.point∈newlyVisible c.store t.store := values ▸ List.mem_map_of_mem hq
      exact (of_decide_eq_true (List.mem_filter.mp exposed).2) (eq ▸ visC)
  have peakY : y.size≤cap := by
    have before := call.output_size
    change y.size+1=k.size at sizeY
    omega
  change Removal live c.store t.store p at del
  obtain ⟨legal,newInputs⟩ := del.legal_call side hit owns
  obtain ⟨out,ans,loc',replace,abstract,ok,reported,result⟩ := native (Store.base (K:=6) y) dir cache
    (inputsAt side c.store sibling.store) loc side p _ mergerRep legal peakY
    (by simp [y,popped,w,Store.base,Store.put,Function.update]) packet' (by simp [y,popped,w,Store.base,Store.put,Function.update])
  let post := out.extend (Store.extra (R:=10) (K:=6) y)
  have linked := (M side).bank_runs (Store.extra (R:=10) (K:=6) y) replace
  rw [Store.extend_base] at linked
  let n := post.put 2 (.ptr slot)
  have recover : resume_.exec post=some n := rfl
  have run := Routine.seq_runs 0 ((down side).sound 0 enter).1 (Routine.seq_runs 0 call
    (Routine.seq_runs 0 (up.sound 0 args).1 (Routine.seq_runs 0 free (Routine.seq_runs 0 linked (resume_.sound 0 recover).1))))
  have selected : (Routine.branch (.equal 5 4) (branch true Q M) (branch false Q M)).Runs z n
      (ticks+(ans.time+7*ans.output.length+6)+26) cap := by
    have near : (branch side Q M).Runs z n (ticks+(ans.time+7*ans.output.length+6)+25) cap := run.mono
      (by change 4+1+(ticks+1+(8+1+(6+1+((ans.time+7*ans.output.length+6)+1+1))))≤_;omega)
      (by change max m.size (max cap (max k.size (max k.size (max cap out.size))))≤_;have := call.output_size;have := replace.output_size;omega)
    cases side <;> exact (Routine.branch_runs testZ near).mono (by omega) (max_le size le_rfl)
  rw [newInputs] at reported ok result
  have reports : (inputsAt side c.store sibling.store).report (inputsAt side t.store sibling.store)=
      newlyVisible (c.store∪sibling.store) (t.store∪sibling.store) := by simp [Inputs.report,newlyVisible]
  rw [reports] at reported result
  have del' := del.union (Finset.disjoint_left.mp separate owns)
  have len := congrArg List.length reported
  simp only [List.length_map] at len
  refine ⟨n,t,ans,loc',(Routine.seq_runs 0 (probe.sound 0 init).1 selected).mono ?_ ?_,?_,?_,?_,?_,?_,ok,?_⟩
  · change 6+1+(ticks+(ans.time+7*ans.output.length+6)+26)≤_
    simp only [ticks,clock,unitCost,Nat.mul_add] at mon ⊢
    omega
  · exact max_le size le_rfl
  · simp only [clock,unitCost,Nat.mul_add] at mon ⊢;omega
  · simpa only [TraversalState.store,forkAt_store] using (PathRun.up step abstract reported loc')
  · simpa only [TraversalState.store,forkAt_store] using del'
  · have heap : n.heap=out.heap := rfl
    have output : n.reg 0 = out.reg 0 := by simp [n,Store.put,Function.update]; rfl
    rw [output,heap];simpa only [TraversalState.store,forkAt_store] using result
  · simp [n,Store.put]
  · refine ⟨_,(Routine.seq_runs 0 (probe.sound 0 init).1 selected).mono le_rfl (max_le size le_rfl),?_⟩
    rw [show probe.cost=6 from rfl]
    simp only [ticks,clock,unitCost,Nat.mul_add,TraversalState.store,forkAt_store] at mon len ⊢
    omega

end DCH.JoinDelete.Physical.ForkPath
