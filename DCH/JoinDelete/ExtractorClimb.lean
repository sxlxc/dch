module

public import DCH.JoinDelete.ExtractorParent
import Mathlib.Tactic

/-! Bottom-up deletion through a funded fork on either side. The smaller child returns the replacement packet. The native program executes the parent Replace internally. -/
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

open Merger.Physical.BridgeCode Finset

/-- Read the owner of the child occurrence directly from its thread. -/
def childAt : ExtractorMove.Code := ops [.read 2 5 2,.read 2 2 1]

def visit (Q : Bool → Routine 16 9) (side : Bool) : Routine 16 9 :=
  .seq 0 (childAt.code 0) (.seq 0 (Q side) (.seq 0 (up.code 0)
    (.seq 0 unwind (.seq 0 ((Zig.algorithm side).bank 6) (resume_.code 0)))))

def climb (Q : Bool → Routine 16 9) : Routine 16 9 :=
  .seq 0 (ForkPath.probe.code 0) (.branch (.equal 5 4) (visit Q true) (visit Q false))

theorem descend {pre : Storage → ℕ → Cache → Inputs → LocatorTable → Prop} {Q : Bool → Routine 16 9} {d : Physical.Directory} {live cap}
    (m : ExtractorMove.Mem) (side : Bool) (left right : PhysicalStep Cache) (c sibling : Node Cache)
    (time units : ℕ) (cache : Cache) (loc : LocatorTable) (p : Point)
    (childNode below slot dir : ℕ) (tag : Word)
    (separate : Disjoint c.store sibling.store) (hit : p∈UpperChain (c.store∪sibling.store)) (owns : p∈c.store)
    (r0 : m.reg 0=.ptr (d.base p)) (r2 : m.reg 2=.ptr slot) (size : m.size≤cap)
    (handle : FingerTree.Code.read m.heap slot 3=some (.ptr (loc.locate p)))
    (test : FingerTree.Code.read m.heap (loc.locate p) 3=some tag) (select_ : tag=.nil ↔ side=true)
    (childNodeAt : FingerTree.Code.read m.heap below 2=some (.ptr childNode))
    (belowAt : FingerTree.Code.read m.heap slot 5=some (.ptr below))
    (first : Handle.firstPass (inputsAt side c.store sibling.store)≤cache.reserve)
    (prepare : ∀k,pre k dir cache (inputsAt side c.store sibling.store) loc →
      PreparedCall d c.store k dir cache (inputsAt side c.store sibling.store) loc)
    (child : Descent (Q side) (sideStep side left right) d live pre cap m.heap ⟨c,time,units⟩ p
      childNode below slot dir cache (inputsAt side c.store sibling.store) loc) :
    let start : TraversalState Cache := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ (n : ExtractorMove.Mem) (t : TraversalState Cache) (ans : CallResult Cache) (loc' : LocatorTable),
      let after : TraversalState Cache := ⟨forkAt side t.tree sibling ans.state loc',t.mergerTime+ans.time,
        t.mergerUnits+(1+(newlyVisible c.store t.store).length+ans.output.length)⟩
      (climb Q).Runs m n (ForkPath.clock after-ForkPath.clock start) (cap+3*c.store.card+sibling.store.card) ∧ ForkPath.clock start≤ForkPath.clock after ∧
      PathRun publicOps left right start p
        ⟨forkAt side t.tree sibling ans.state loc',t.mergerTime+ans.time,
          t.mergerUnits+(1+(newlyVisible c.store t.store).length+ans.output.length)⟩
        (newlyVisible start.store (t.store∪sibling.store)) ∧
      Removal live start.store (t.store∪sibling.store) p ∧
      Transfer d n.heap (newlyVisible start.store (t.store∪sibling.store)) (n.reg 0) loc'
        (fun k => Paired d dir k ans.state (inputsAt side t.store sibling.store) loc') ∧
      n.reg 2=.ptr slot ∧ Paired d dir n.heap ans.state (inputsAt side t.store sibling.store) loc' ∧
      sideStep side left right ⟨c,time,units⟩ p t (newlyVisible c.store t.store) ∧
      (∃u v : Local, v.heap=n.heap ∧ Response Zig.algorithm d dir u v cache (inputsAt side c.store sibling.store)
        loc side p (newlyVisible c.store t.store) ans loc' ∧ v.reg 0=n.reg 0 ∧
        Protected u v dir (inputsAt side c.store sibling.store)
          ((inputsAt side c.store sibling.store).replace side p (newlyVisible c.store t.store)) ∧
        pre u.heap dir cache (inputsAt side c.store sibling.store) loc ∧
        Removal live c.store t.store p) ∧
      ∃ ticks, (climb Q).Runs m n ticks (cap+3*c.store.card+sibling.store.card) ∧
        ticks+92*(newlyVisible start.store (t.store∪sibling.store)).length+180≤ForkPath.clock after-ForkPath.clock start := by
  dsimp only
  let z := ((m.put 5 (.ptr (loc.locate p))).put 5 tag).put 4 .nil
  obtain ⟨sr,sl,loc_⟩ := fetch handle
  obtain ⟨hr,hl,tag_⟩ := fetch test
  have init : ForkPath.probe.exec m=some z := by
    simp [ForkPath.probe,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,r2,sl,loc_,hl,tag_,z,Store.put,Function.update]
  have testZ : (Comparison.equal 5 4).target z=some side := by
    cases side <;> simp_all [Comparison.target,z,Store.put,Function.update]
  let u := (z.put 1 (.ptr childNode)).put 2 (.ptr below)
  obtain ⟨cr,cl,node_⟩ := fetch childNodeAt
  have back_ : sr 5=.ptr below := by simpa [FingerTree.Code.read,sl] using belowAt
  have enter : childAt.exec z=some u := by
    simp [childAt,BridgeCode.ops,Script.exec,Atom.exec,show z.reg 2=.ptr slot from r2,
      show z.heap.lookup below=some cr from cl,node_,show z.heap.lookup slot=some sr from sl,back_,u,Store.put,Function.update]
    funext i
    by_cases h : i=1 <;> by_cases j : i=2 <;> simp [Function.update,h,j]
  have visC := mem_upperChain.mpr (mem_vertexFinset.mp
    (visible_in_child subset_union_left owns (mem_vertexFinset.mpr (mem_upperChain.mp hit))))
  obtain ⟨k,t,call,mon,step,del,packet,ret,above,pub_,dir_,removed,mergerRep⟩ :=
    child u rfl r0 (by simp [u,Store.put,Function.update]) (by simp [u,Store.put]) visC size
  let extra := cap+3*c.store.card+sibling.store.card
  have room : m.size≤extra := by unfold extra; omega
  let ticks := ForkPath.clock t-ForkPath.clock ⟨c,time,units⟩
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

  obtain ⟨out,ans,loc',edit,guard,peak⟩ := at_parent (u:=Store.base (K:=6) y)
    side (prepare _ mergerRep) first separate hit owns del
    (by simp [y,popped,w,Store.base,Store.put,Function.update])
    (by simp [y,popped,w,Store.base,Store.put,Function.update]) packet'
  have replace := edit.native.mono (Nat.le_add_right _ (7*ans.output.length+6))
    (le_trans peak (show y.size+3*c.store.card+sibling.store.card≤extra by unfold extra;omega))
  have abstract := edit.run
  have ok := edit.resident
  have reported := edit.decoded
  have result := edit.packet
  rw [←Nat.add_assoc] at replace
  let post := out.extend (Store.extra (R:=10) (K:=6) y)
  have linked := (Zig.algorithm side).bank_runs (Store.extra (R:=10) (K:=6) y) replace
  rw [Store.extend_base] at linked
  let n := post.put 2 (.ptr slot)
  have recover : resume_.exec post=some n := rfl
  have run := Routine.seq_runs 0 (childAt.sound 0 enter).1 (Routine.seq_runs 0 call
    (Routine.seq_runs 0 (up.sound 0 args).1 (Routine.seq_runs 0 free (Routine.seq_runs 0 linked (resume_.sound 0 recover).1))))
  have selected : (Routine.branch (.equal 5 4) (visit Q true) (visit Q false)).Runs z n
      (ticks+(ans.time+7*ans.output.length+6)+26) extra := by
    have near : (visit Q side).Runs z n (ticks+(ans.time+7*ans.output.length+6)+25) extra := run.mono
      (by change 4+1+(ticks+1+(8+1+(6+1+((ans.time+7*ans.output.length+6)+1+1))))≤_;omega)
      (by change max m.size (max cap (max k.size (max k.size (max extra out.size))))≤_;have := call.output_size;have := replace.output_size;omega)
    cases side <;> exact (Routine.branch_runs testZ near).mono (by omega) (max_le room le_rfl)
  rw [newInputs] at reported ok result
  have reports : (inputsAt side c.store sibling.store).report (inputsAt side t.store sibling.store)=
      newlyVisible (c.store∪sibling.store) (t.store∪sibling.store) := by simp [Inputs.report,newlyVisible]
  rw [reports] at reported result
  have del' := del.union (Finset.disjoint_left.mp separate owns)
  have len := congrArg List.length reported
  simp only [List.length_map] at len
  refine ⟨n,t,ans,loc',(Routine.seq_runs 0 (ForkPath.probe.sound 0 init).1 selected).mono ?_ ?_,?_,?_,?_,?_,?_,ok,step,⟨_,out,rfl,edit,by simp [n,Store.put,Function.update];rfl,guard,mergerRep,del⟩,?_⟩
  · change 6+1+(ticks+(ans.time+7*ans.output.length+6)+26)≤_
    simp only [ticks,ForkPath.clock,unitCost,Nat.mul_add] at mon ⊢
    omega
  · exact max_le room le_rfl
  · simp only [ForkPath.clock,unitCost,Nat.mul_add] at mon ⊢;omega
  · simpa only [TraversalState.store,forkAt_store] using (PathRun.up step abstract reported loc')
  · simpa only [TraversalState.store,forkAt_store] using del'
  · have heap : n.heap=out.heap := rfl
    have output : n.reg 0 = out.reg 0 := by simp [n,Store.put,Function.update]; rfl
    rw [output,heap];simpa only [TraversalState.store,forkAt_store] using result
  · simp [n,Store.put]
  · refine ⟨_,(Routine.seq_runs 0 (ForkPath.probe.sound 0 init).1 selected).mono le_rfl (max_le room le_rfl),?_⟩
    rw [show ForkPath.probe.cost=6 from rfl]
    simp only [ticks,ForkPath.clock,unitCost,Nat.mul_add,TraversalState.store,forkAt_store] at mon len ⊢
    omega


end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
