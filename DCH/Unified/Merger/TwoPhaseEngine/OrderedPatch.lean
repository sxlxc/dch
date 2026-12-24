module
public import DCH.Unified.Merger.TwoPhaseEngine.OrderFootprint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}


open ColumnRay MergerBands RetireQueue SideQueue Opening TaggedLane

abbrev SweepCode := Routine (R_win+R_tp+R_tp) 10
abbrev SweepState := Store (R_win+R_tp+R_tp) 10

def SweepAudit {N : ℕ} (P : Routine N 10) (s t : Store N 10) (work peak : ℕ) :=
  ∃ last, P.code last = .halt ∧ ∃ call : P.machine.Call (P.state P.first s) (P.state last t),
    call.time ≤ work ∧ call.space ≤ peak ∧
    ∀ i, (i ∈ s.heap ∨ ∃ u ∈ call.states, i ∈ u.heap) → i ∉ t.heap →
      ∃ u ∈ call.states, Hardware.Releases u i

theorem sweep_audit {N : ℕ} {P : Routine N 10} {a b : Store N 10} {k n : ℕ} (run : P.Runs a b k n) :
    SweepAudit P a b k n := by
  obtain ⟨last,halt,trace⟩ := run
  obtain ⟨call,time,space⟩ := trace.call halt
  refine ⟨last,halt,call,time,space,?_⟩
  intro i live gone
  apply Hardware.temporary call.exec _ gone
  rcases live with start|seen
  · refine ⟨_,?_,show i ∈ (P.state P.first a).heap from start⟩
    have first {M : PointerMachine} {s t : M.State} {ops states}
        (exec : M.transitions.Execution s ops t states) : s ∈ states := by
      cases exec <;> simp
    exact first call.exec
  exact seen


def orderedPatch (b : Bool) : SweepCode := Banks.join (orderedOpen b) readPatch (port 27)

def sweepStart (e : EngineInput τ scan) :=
  Banks.store (orderStart e).reg (taggedPorts e) e.state.heap

theorem Stage2Input.orderedPatch_runs (e : Stage2Input τ scan) (legal : J.Legal) :
    let start := sweepStart e.toEngineInput
    let cap := e.state.size + C_col_space*(3+xs.length)
    ∃ (t : Opening.Mem) (y z : State), ∃ hist m gone h o q k,
      let out := Banks.store (Banks.store t.reg y.reg y.heap).reg z.reg z.heap
      (orderedPatch b).Runs start out k cap ∧ SweepAudit (orderedPatch b) start out k cap ∧
      ReleasesAll (openStationary b) (routeStart e.toEngineInput) t 4667 e.state.size gone ∧
      OpenOrder e.toEngineInput t y hist m gone ∧
      Split z.heap o y.heap ∧ Padded z scan.patch.rows q o ∧
      Split y.heap h (e.ext ∪ f) ∧ SpineFront.SurvivingCutPins scan.data z.heap ∧
      h.keys = ((hist.map Prod.snd).flatMap SiteData.ids).toFinset ∧
      ((hist.map Prod.snd).flatMap SiteData.ids).Nodup ∧ Worklist z.heap (hist.map Prod.snd) ∧
      k + reserve (2+xs.length) q + archiveReserve (stream false hist) ≤
        archiveReserve (stream false e.rows) + surcharge m + 4945 + TaggedBuild.rate*(3+xs.length) := by
  intro start cap
  obtain ⟨t,y,hist,m,gone,go,_,release,order⟩ := e.toEngineInput.orderedOpen_runs
  obtain ⟨h,part,keys,nd⟩ := order.frame
  let v : State := ⟨taggedPorts e.toEngineInput,y.heap⟩
  have west : v.reg (port 31) = .ptr scan.patch.west.node := by
    simp [v,taggedPorts,Store.put,Fusion.ports (i:=31) (j:=30) (by decide)]
  have east : v.reg (port 30) = .ptr scan.patch.east.node := by simp [v,taggedPorts,Store.put]
  obtain ⟨src,⟨j,path⟩,_⟩ := e.lanes b
  have full : Tagged v.heap (scan.data.lane b) j := by
    apply path.move
    intro w mw
    obtain ⟨_,_,eq⟩ := List.append_of_mem mw
    obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read path eq
    exact lookup_same (included part.eq part.sep) (Finmap.mem_of_lookup_eq_some rd)
  obtain ⟨z,o,q,n,build,sp,tree,bill⟩ := readTaggedPatch_runs (t:=v) full src legal west east
  have limited : v.size ≤ e.state.size := go.output_size
  have run := (Banks.runs (port 27) go build).mono le_rfl
    (show _ ≤ cap from max_le (Nat.le_add_right ..) (Nat.add_le_add_right limited _))
  have sub : CertRefine.Seed.Contains e.ext z.heap :=
    fun _ _ rd => included sp.eq sp.sep _ _ (included part.eq part.sep _ _ (e.caller.read rd))
  refine ⟨t,y,z,hist,m,gone,h,o,q,_,run,sweep_audit run,release,order,sp,tree,
    e.caller.eq ▸ part,?_,keys,nd,Fusion.Worklist_mono order.work (included sp.eq sp.sep),?_⟩
  · intro d c mc
    obtain ⟨⟨l,r⟩,a,b,br,⟨u,v,lu,lv,ua,vb⟩,row,lk,fields⟩ := e.pins d c mc
    exact ⟨⟨sub _ _ l,sub _ _ r⟩,a,b,br,⟨u,v,sub _ _ lu,sub _ _ lv,ua,vb⟩,
      row,sub _ _ lk,fields⟩
  rw [order.bill]
  omega

end DCH.Unified.Merger.TwoPhaseEngine
