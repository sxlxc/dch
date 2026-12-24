module

public import DCH.Merger.Machine.ReplacePreparedWindow
public import DCH.Merger.Machine.LostEqualityReserve

/-! Locate the old slice from its two boundary guards, follow the
new guard chain, and allocate the new incoming sites. The input has
no new site rows, stamps, interval cursors or bridge queues. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Mem}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
variable {plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch} {oldRows : List SiteRow} {u : Mem}
local notation "jobs" => drafts plan.nextFaces patch.window.live

def WindowPlan.DraftData (plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch) (h : Storage) (z : Draft) :=
  Draft.Ready h plan.P plan.pub z ∧ ∀a b,z.ends=some (a,b) → a.addr∉plan.P ∧ b.addr∉plan.P ∧
    ∀end_∈[a,b],∀pair∈end_.edge,Routing h plan.loc plan.inc pair.1 ∧ Routing h plan.loc plan.inc pair.2

structure WindowPlan.Queued (plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch) (s : Mem) (oldRows : List SiteRow) : Prop where
  prior : MarkedSites s.heap plan.faces plan.pub plan.owner whole plan.start oldRows plan.P plan.D plan.loc plan.inc d
  pending : Pending s.heap plan.owner plan.pub (drafts plan.nextFaces patch.window.live).reverse
  data : ∀z∈drafts plan.nextFaces patch.window.live,plan.DraftData s.heap z
  reserved : ∀i∈plan.P,i∈s.heap.keys
  low : s.reg 60=.ptr (plan.owner (ownerKey patch.low))
  high : s.reg 61=.ptr (plan.owner (ownerKey patch.high))
  cur : s.reg 80=guardHead plan.owner (drafts plan.nextFaces patch.window.live).reverse
  nil_ : s.reg 5=.nil
  zero : s.reg 19=.scalar 0

def locateBuild : Routine R F := .seq 5 (positions.code 5) buildWindow

structure WindowPlan.Assembled (plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (s : Mem) (oldRows : List SiteRow) (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch u) : Prop where
  parent : x.toWindowPlan=plan
  allocation : Allocated s.heap u.heap (x.middle.map SiteRow.addr)
  parts : oldRows=x.w.before++x.w.middle++x.w.after_
  ports : ∀i : Reg,i∈[0,1,2,3,5,16,17,19,24,25,26,27,49] → u.reg i=s.reg i

theorem WindowPlan.Queued.rows (q : plan.Queued s oldRows)
    {middle : List SiteRow} (al : Allocated s.heap u.heap (middle.map SiteRow.addr))
    (ends : middle.map SiteRow.ends=List.map Draft.ends jobs) :
    ∀v∈middle,v.Private plan.P ∧ contents u.heap plan.loc plan.inc v := by
  intro v mv
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp (ends ▸ List.mem_map_of_mem (f:=SiteRow.ends) mv)
  have both (a b) (m : v.ends=some (a,b)) := (q.data z mz).2 a b (eq.trans m)
  refine ⟨fun a b m => ⟨(both a b m).1,(both a b m).2.1⟩,?_⟩
  intro a b m e me pair mp
  obtain ⟨l,r⟩ := (both a b m).2.2 e me pair mp
  exact ⟨Routing.allocated al l,Routing.allocated al r⟩

theorem WindowPlan.Queued.assemble (q : plan.Queued s oldRows) :
    let m := patch.window.live.records.length
    ∃(u : Mem) (x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch u),
      locateBuild.Runs s u (30*m+27) (s.size+m) ∧ plan.Assembled s oldRows x := by
  obtain ⟨w,r,parts,locate_,heap,cur,end_,prev,_,keep⟩ :=
    ResidentSites.locate patch s q.prior.resident q.low q.high
  have prior : MarkedSites s.heap plan.faces plan.pub plan.owner whole plan.start
      (w.before++w.middle++w.after_) plan.P plan.D plan.loc plan.inc d := parts ▸ q.prior
  have stop := prior.resident.directory.links.stop_live
  have live : Readable (r.reg 55) r.heap := by rw [end_,heap];exact stop
  obtain ⟨u,middle,rs,run,al,built,regs⟩ :=
    build_window r jobs (heap ▸ q.pending) (fun _ m => heap ▸ (q.data _ m).1)
      (fun i m => heap ▸ q.reserved i m) live ((keep 80 (by decide)).trans q.cur)
      ((keep 5 (by decide)).trans q.nil_) ((keep 19 (by decide)).trans q.zero)
  rw [heap] at al
  rw [end_] at built
  have marks := built.marks
  rw [draft_keys] at marks
  have owners : rs.map Prod.snd=patch.window.live.records.map (fun z => plan.owner (ownerKey z)) := by
    rw [built.owners]
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map plan.owner)
      (draft_keys plan.nextFaces patch.window.live)
  have safe (j : Reg) (mj : windowSafe j) := regs.keep j mj
  have ports (i : Reg) (mi : i∈[0,1,2,3,5,16,17,19,24,25,26,27,49]) : u.reg i=s.reg i := by
    refine (safe i ?_).trans (keep i ?_) <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mi <;>
      rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (try unfold windowSafe) <;> decide
  let x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch u :=
    ⟨plan,w.lift al,MarkedSites.allocated al prior,middle,rs,draft_image _ _ built.ends,built.links,
      marks,q.rows al built.ends,fun a _ => base_live al (q.reserved _ (plan.private_ a)),
      owners,built.cells,built.stamps,prior.fresh al,(safe _ (by unfold windowSafe;decide)).trans cur,
      (safe _ (by unfold windowSafe;decide)).trans end_,regs.head.trans (by rw [end_];rfl),regs.end_.trans end_,
      (safe _ (by unfold windowSafe;decide)).trans prev,regs.null,regs.zero,
      (ports _ (by decide)).trans q.nil_,(ports _ (by decide)).trans q.zero⟩
  have size : r.size=s.size := congrArg (fun h : Storage => h.keys.card) heap
  have call := Routine.seq_runs 5 locate_ run
  rw [size,draft_count] at call
  exact ⟨u,x,call.mono (by change 7+1+(30*_+19)≤_;omega) (by omega),rfl,al,parts,ports⟩

end DCH.Merger.Physical.PaperReplace
