module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Input

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open DisjointCore DisjointCoreBack DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Mem Split)

theorem prepareRenew_runs {j : Fin 10} {high : Bool} {s c l v m g b : Mem} {retired base : Heap}
    {vs : List Loc} {w : Renew.Window} {cs kept : List Cut} {e : Slab.Hook} {after_ : Word}
    (a : Input j high s c l v m g b retired base vs w cs kept e after_) :
    ∃ t p, (prepareRenew j high).Runs (prepStore c.reg l.reg v.reg m.reg g.reg b.reg s.heap)
      t (prepCost w cs) (s.size+w.size) ∧ p.vs = vs ∧ p.w = w ∧
      p.old = cs.map Cut.addr ∧ p.hook = e ∧ p.after_ = after_ ∧
      slabStore t = ⟨p.args,t.heap⟩ ∧ Slab.Ready p t.heap (trimmed base vs) := by
  obtain ⟨x,cutRun,cutPart,old,pre,post,root⟩ :=
    collectCuts_runs (s:=⟨c.reg,s.heap⟩) j a.initial a.owned a.cuts a.entry
      ⟨a.boundary.cursor,a.boundary.back,a.boundary.tail⟩ a.rootReg a.postReg a.cutNil
  obtain ⟨y,laneRun,lanePart,afterEq,last,laneHead⟩ :=
    trim_runs (s:=⟨l.reg,x.heap⟩) cutPart a.next a.laneLast a.laneNil
  obtain ⟨z,scanRun,⟨scratch,scanPart,ready⟩⟩ := scratchRoutine_runs
    (v:=⟨v.reg,y.heap⟩) (Split.baseSub lanePart)
    ⟨a.scratch.lane,a.scratch.vertices,a.scratch.points,a.scratch.markers,a.scratch.guards,a.scratch.gaps⟩
  let d := renewRegs (z.reg vertexOut) (z.reg markerOut) (z.reg guardOut) (z.reg gapOut)
  let p : Slab.Plan := ⟨vs,w,cs.map Cut.addr,e,after_,d⟩
  have tailRun := Banks.runs gapOut laneRun scanRun
  have full := Banks.runs (Banks.right 16 _ gapOut) cutRun tailRun
  let r := (Banks.store x.reg (Banks.store y.reg z.reg z.heap).reg z.heap).reg
  have loaded := loadArgs_runs r z.heap
  have capX : x.size ≤ s.size := cutRun.output_size
  have capY : y.size ≤ x.size := laneRun.output_size
  have capZ : z.size ≤ y.size+w.size := scanRun.output_size
  have output : loadRegs (updates r) (fun _ => .nil) = p.args := by
    apply loadSpec p r
    · simpa [r,retireSrc,p,cutFront] using old
    · simpa [r,trimSrc,p,Slab.Plan.stop,laneTail] using last
    · simpa [r,trimSrc] using afterEq
    · simpa [r,retireSrc] using post
    · simpa [r,retireSrc] using pre
    · simpa [r,retireSrc] using root
    · simpa [r,trimSrc] using laneHead.trans a.laneHead
    simp [r,scanSrc,p,d]
  rw [output] at loaded
  have run := Routine.seq_runs (retirePort 8) ((workRoutine j high).bank_runs (fun _ => .nil) full) loaded
  change (prepareRenew j high).Runs (prepStore c.reg l.reg v.reg m.reg g.reg b.reg s.heap) _ _ _ at run
  obtain ⟨combined,_⟩ := Split.combine scanPart lanePart
  have part : Split z.heap (detached retired cs) (scratch ∪ trimmed base vs) := by
    exact ((lanePart.eq ▸ scanPart : Split z.heap scratch (detached retired cs ∪ trimmed base vs)).swap lanePart.sep).1
  have slice : p.slice (scratch ∪ trimmed base vs) = scratch ∪ trimmed base vs := by
    have eq : updField (trimmed base vs) (laneTail vs) 1 .nil = trimmed base vs := by
      unfold trimmed
      cases e : laneTail vs with
      | none => simp
      | some i =>
        unfold updField
        cases h : base.lookup i <;> simp [h,Finmap.lookup_insert,Finmap.insert_insert,Function.update_idem]
    have sep := (rows_disjoint_union_left.mp combined.sep).1
    change updField (scratch ∪ trimmed base vs) (laneTail vs) 1 .nil = _
    rw [rows_union_comm sep,updField_union_left _ _ (rows_disjoint_comm sep)
      (fun i hi => Finmap.mem_keys.mp (by simpa [trimmed] using a.last i hi)),eq,rows_union_comm (rows_disjoint_comm sep)]
  have key : (detached retired cs).keys = retired.keys := by simp [detached]
  refine ⟨_,p,run.mono ?_ ?_,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · unfold prepCost;omega
  · change max (max s.size (max x.size (y.size+w.size))) z.size ≤ s.size+w.size
    omega
  · unfold slabStore; simp [Function.comp_def,outputPort]
  refine ⟨⟨_,_,cs,part,rfl,a.owned.same key,a.cuts.tidy a.unique,detachedDefs a.owned a.definitions,
    slice.symm ▸ ready⟩,⟨(a.laneStop ▸ a.scratch.lane).toPath,a.simple,a.caches,a.freshOnLane⟩,
    ?_,?_,?_,?_,a.pool,a.marks⟩
  · simpa [trimmed] using a.root
  · simpa [Live,trimmed,p] using a.pre
  · simpa [Live,trimmed,p] using a.post
  simpa [Live,trimmed,p,Slab.Plan.stop,laneTail] using a.last

theorem prepCost_linear {j : Fin 10} {high : Bool} {s c l v m g b : Mem} {retired base : Heap}
    {vs : List Loc} {w : Renew.Window} {cs kept : List Cut} {e : Slab.Hook} {after_ : Word}
    (a : Input j high s c l v m g b retired base vs w cs kept e after_) :
    prepCost w cs ≤ 80 * (1+vs.length+w.markers.length+(cs++kept).length+w.gaps.length) ∧
      w.size ≤ vs.length+w.markers.length+(cs++kept).length+w.gaps.length := by
  have verts := congrArg List.length a.scratch.points
  obtain ⟨_,_,guards,ids⟩ := a.scratch.guards
  have cuts := guards.length_eq
  have count := congrArg List.length ids
  simp only [List.length_map] at count
  simp only [List.length_map] at verts
  simp only [List.length_append]
  unfold prepCost scratchCost Renew.Window.size
  omega

def prepareAndRenew (j : Fin 10) (high : Bool := false) : Routine PrepWidth 10 :=
  .seq (retirePort 8) (prepareRenew j high) (RegisterMap.program (Slab.routine j) (Banks.right _ _))

theorem prepareAndRenew_runs {j : Fin 10} {high : Bool} {s c l v m g b : Mem} {retired base : Heap}
    {vs : List Loc} {w : Renew.Window} {cs kept : List Cut} {e : Slab.Hook} {after_ : Word}
    (a : Input j high s c l v m g b retired base vs w cs kept e after_) :
    ∃ t p, (prepareAndRenew j high).Runs (prepStore c.reg l.reg v.reg m.reg g.reg b.reg s.heap)
      t (prepCost w cs + 1 + p.cost) (s.size+3*w.size+2*vs.length) ∧
      Slab.Result p j (trimmed base vs) t.heap := by
  obtain ⟨u,p,prep,lv,lw,_,_,_,ports,ready⟩ := prepareRenew_runs a
  obtain ⟨t,run,out⟩ := Slab.routine_runs j ready
  have gathered : RegisterMap.gather (Banks.right WorkWidth Slab.Width) u = ⟨p.args,u.heap⟩ := ports
  have lifted := RegisterMap.runs (Slab.routine j) (Banks.right WorkWidth Slab.Width) u.reg run
  rw [← gathered,RegisterMap.store_gather] at lifted
  refine ⟨_,p,(Routine.seq_runs (retirePort 8) prep lifted).mono le_rfl ?_,out⟩
  have bound : u.heap.keys.card ≤ s.size+w.size := prep.output_size
  rw [Slab.Plan.space,lv,lw]
  omega

#print axioms prepareRenew_runs
#print axioms prepCost_linear
#print axioms prepareAndRenew_runs

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
