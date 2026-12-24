module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutPair
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SharedSwitch
import Mathlib.Tactic

/-! Run the preparation proof using only the persistent rows actually
read by its scratch producer. Determinism identifies the scratch cells
and their register addresses with those of the original preparation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Row Split Mem)
open BackChain Retiring RenewPrep
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Replay
variable {h g f a b : Heap} {i : ℕ} {vs : List Loc} {p : Slab.Plan}
  {j : Fin 10} {d : Bool} {m : Mem}


theorem inject {q : Slab.Plan} (eq : p.args = q.args) : p.d = q.d := by
  funext k
  have e := congrFun eq (renewPort k)
  simpa only [renewPort,Slab.Plan.args,Slab.inputs,Banks.left_reg,Banks.right_reg] using e

theorem scratch (z : Preparation j d m) (sub : HeapSub f (trimmed z.base z.vs))
    (input : ScratchInput d z.v z.m z.g z.b f z.w z.vs z.kept) :
    ∃ tmp, Split z.output.heap tmp (detached z.retired z.cs ∪ trimmed z.base z.vs) ∧
      Renew.Ready ⟨z.plan.d,tmp ∪ f⟩ z.w f := by
  let a := z.input
  obtain ⟨x,cutRun,cutPart,old,pre,post,root⟩ :=
    collectCuts_runs (s:=⟨z.c.reg,m.heap⟩) j a.initial a.owned a.cuts a.entry
      ⟨a.boundary.cursor,a.boundary.back,a.boundary.tail⟩ a.rootReg a.postReg a.cutNil
  obtain ⟨y,laneRun,lanePart,afterEq,last,laneHead⟩ :=
    trim_runs (s:=⟨z.l.reg,x.heap⟩) cutPart a.next a.laneLast a.laneNil
  obtain ⟨t,scanRun,⟨tmp,scanPart,ready⟩⟩ := scratchRoutine_runs
    (v:=⟨z.v.reg,y.heap⟩) (subTrans sub (Split.baseSub lanePart))
    ⟨input.lane,input.vertices,input.points,input.markers,input.guards,input.gaps⟩
  let ds := renewRegs (t.reg vertexOut) (t.reg markerOut) (t.reg guardOut) (t.reg gapOut)
  let q : Slab.Plan := ⟨z.vs,z.w,z.cs.map Cut.addr,z.hook,z.after_,ds⟩
  have tailRun := Banks.runs gapOut laneRun scanRun
  have full := Banks.runs (Banks.right 16 _ gapOut) cutRun tailRun
  let r := (Banks.store x.reg (Banks.store y.reg t.reg t.heap).reg t.heap).reg
  have output : loadRegs (updates r) (fun _ => .nil) = q.args := by
    apply loadSpec q r
    · simpa [r,retireSrc,q,cutFront] using old
    · simpa [r,trimSrc,q,Slab.Plan.stop,laneTail] using last
    · simpa [r,trimSrc] using afterEq
    · simpa [r,retireSrc] using post
    · simpa [r,retireSrc] using pre
    · simpa [r,retireSrc] using root
    · simpa [r,trimSrc] using laneHead.trans a.laneHead
    simp [r,scanSrc,q,ds]
  have loaded := loadArgs_runs r t.heap
  rw [output] at loaded
  have run := Routine.seq_runs (retirePort 8)
    ((workRoutine j d).bank_runs (fun _ => .nil) full) loaded
  change (prepareRenew j d).Runs (Banks.store z.work.reg (fun _ => .nil) m.heap) _ _ _ at run
  obtain ⟨_,eq₁,c₁,_,_⟩ := z.spec.1.call
  obtain ⟨_,eq₂,c₂,_,_⟩ := run.call
  have out := eq₁.symm.trans ((congrArg _ (c₁.unique c₂).1).trans eq₂)
  have regs : z.plan.args = q.args := by
    funext k
    rw [←z.arg k,out,outputPort,Banks.right_reg]
  exact ⟨tmp,(congrArg Store.heap out).symm ▸ (lanePart.eq ▸ scanPart),
    by rw [inject regs];exact ready⟩

def saved (z : Preparation j d m) := detached z.retired z.cs

theorem saved_keys (z : Preparation j d m) :
    (saved z).keys = (z.cs.flatMap Cut.ids).toFinset := by
  simp [saved,detached,z.input.owned.keys]

structure Reads (z : Preparation j d m) (f : Heap) : Prop where
  sub : HeapSub f (trimmed z.base z.vs)
  scan : ScratchInput d z.v z.m z.g z.b f z.w z.vs z.kept
  root : z.hook.root ∈ f.keys
  pre : Live f z.hook.pre
  post : Live f z.hook.post
  stop : Live f (laneTail z.vs)
  marks : Slab.MarksReady f (z.cs.map Cut.addr) z.vs z.w.result.2

theorem slice_trimmed (z : Preparation j d m) :
    z.plan.slice (trimmed z.base z.vs) = trimmed z.base z.vs := by
  have stop : z.plan.stop = laneTail z.vs := by rw [Slab.Plan.stop,z.spec.2.1];rfl
  rw [Slab.Plan.slice,stop,trimmed]
  cases e : laneTail z.vs with
  | none => rfl
  | some i =>
    unfold updField
    cases h : z.base.lookup i <;> simp [h,Finmap.lookup_insert,Finmap.insert_insert,Function.update_idem]

theorem foot {z : Preparation j d m} (a : Reads z f) :
    ∃ tmp, Slab.Footprint z.plan z.output.heap (saved z) tmp f ∧ tmp.Disjoint m.heap := by
  obtain ⟨tmp,split,ready⟩ := scratch z a.sub a.scan
  have dis : (saved z).Disjoint (trimmed z.base z.vs) := by
    intro i m n
    exact z.input.initial.sep i (by simpa only [saved,detached,←Finmap.mem_keys,updField_keys] using m)
      (by simpa only [trimmed,←Finmap.mem_keys,updField_keys] using n)
  obtain ⟨part,away⟩ := split.swap dis
  have apart : tmp.Disjoint m.heap := by
    intro i mi n
    apply split.sep i mi
    rw [z.input.initial.eq] at n
    simpa only [detached,trimmed,←Finmap.mem_keys,Finmap.keys_union,updField_keys] using n
  have cover : Shared.rest z.output.heap (saved z) tmp = trimmed z.base z.vs := by
    apply Finmap.ext_lookup
    intro i
    simp only [Shared.rest,Arena.clearedRows_lookup,Finset.mem_toList,Finset.mem_union,Finmap.mem_keys]
    split
    · symm
      apply Finmap.lookup_eq_none.mpr
      intro n
      rcases ‹_ ∨ _› with h | h
      · exact dis _ h n
      exact (rows_disjoint_union_right.mp split.sep).2 _ h n
    have off := not_or.mp (show ¬(i ∈ saved z ∨ i ∈ tmp) by assumption)
    unfold saved at off
    rw [part.eq,Finmap.lookup_union_right off.1,Finmap.lookup_union_right off.2]
  obtain ⟨_,v,w,old,e,_⟩ := z.spec
  have pt : HeapSub f (z.plan.slice (Shared.rest z.output.heap (saved z) tmp)) := by
    rw [cover,slice_trimmed]
    exact a.sub
  have ready' : Renew.Ready ⟨z.plan.d,tmp ∪ f⟩ z.plan.w f := w.symm ▸ ready
  refine ⟨tmp,⟨⟨_,part,(rows_disjoint_union_right.mp split.sep).2⟩,pt,?_,
    ⟨z.cs,old.symm,z.input.owned.same (by simp [saved,detached]),
      z.input.cuts.tidy z.input.unique,detachedDefs z.input.owned z.input.definitions⟩,
      ready',?_,by rw [e];exact a.root,by rw [e];exact a.pre,by rw [e];exact a.post,
      by rw [Slab.Plan.stop,v];exact a.stop,by rw [w];exact z.input.pool,
      by rw [v,w,old];exact a.marks⟩,apart⟩
  · intro i m n
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp n
    exact (rows_disjoint_union_right.mp split.sep).2 i m (Finmap.mem_of_lookup_eq_some (a.sub _ _ lk))
  rw [v,w]
  exact ⟨(z.input.laneStop ▸ a.scan.lane).toPath,z.input.simple,z.input.caches,z.input.freshOnLane⟩

end Replay
end DCH.Unified.Merger.PhysMergerFinal.Finish
