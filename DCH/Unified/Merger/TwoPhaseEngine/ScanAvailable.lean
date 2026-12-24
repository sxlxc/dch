module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanWindow
public import DCH.Unified.Merger.TwoPhaseEngine.ScanInventory
public import DCH.Unified.Merger.TwoPhaseEngine.ScanPayment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical
open GuardWindowBridge Schedule
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {x : Data} {h base : Heap} {loc : Point → Loc} {limit : ℕ}
  {js jobs : List (Job S T H)} {done : List SiteData} {input initial : Triple}
  {W : EdgeWindows S (discretize T H)} {events prior : List Event} {fees : List ℕ}
variable {m : ℕ}
open SplitterFast (fastSplitter)

theorem available_of_routes (data : ScanData x sd τ h S T H loc)
    (access : Contact.AccessPath x (!sd) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!sd))
    (init : ScanFrame base initial jobs [] prior) (room : Space m jobs [])
    (cap : peak base m + 9 * probes jobs + 9 ≤ limit) (inc : Seed.Contains h base)
    (prep : PreparedJobs x sd τ jobs) (live : PresentJobs x sd τ h (primaryState initial) jobs)
    (search : Bool → Update.Query) :
    Available x sd τ h loc limit W initial jobs [] prior := by
  intro input j js done events fees seen
  obtain ⟨frame,budget,⟨⟨s,a,b,bottom,rfl,layout⟩,retained,log⟩,sub,space,bound⟩ :=
    seen.capacity init room cap inc
  obtain ⟨ready,_,model⟩ := seen.prepared data prep _ List.mem_cons_self
  have present := seen.present data prep live
  rw [primaryState_pack] at present
  obtain ⟨res,u,mu,_,_,cursor,_,le,_⟩ := present _ List.mem_cons_self
  have vertex : u.eval τ ∈ ClippedChain T ∅ := by
    rw [Contact.raw_chain,←mem_upperChain,←data.contact.other.chain.order]
    exact List.mem_map_of_mem mu
  refine Enabled.of_pending data layout space bound sub res ready model
    (start:=u.eval τ) (fun _ => ⟨by rw [access.inverse _ mu];exact cursor,vertex,le⟩)
    ?_ retained log search a b
  intro w g n t i l r c _ fork q free fit
  exact fork.normalWindow layout data access exactRows sub ready model free fit

/-- No invariant for future visits is required from the caller. Each
reached queue is reconstructed from its own physical scan history. -/
theorem scan_of_routes (data : ScanData x sd τ h S T H loc)
    (access : Contact.AccessPath x (!sd) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!sd))
    (init : ScanFrame base initial jobs [] prior) (room : Space m jobs [])
    (cap : peak base m + 9 * probes jobs + 9 ≤ limit) (inc : Seed.Contains h base)
    (prep : PreparedJobs x sd τ jobs) (live : PresentJobs x sd τ h (primaryState initial) jobs)
    (search : Bool → Update.Query)
    (head : initial.reg (primary (slot (Emit.source 3))) = headE prior) :
    ∃ out ys later results ops work ids,
      scanLoop.Runs initial out work limit ∧ SweepAudit scanLoop initial out work limit ∧ Halt out ∧
      out.reg (primary (slot (arg 9))) = .nil ∧
      Region out.heap base (ids ++ ys.flatMap SiteData.ids) ∧ ids.length ≤ 9 * probes jobs ∧
      (∀ z ∈ ys, Clean out.heap z) ∧ List.IsSuffix prior later ∧ Contact.Log out.heap later ∧
      out.reg (primary (slot (Emit.source 3))) = headE later ∧ Reports W jobs results ∧
      Emissions τ prior later results ∧ later.length ≤ prior.length + 2*decisions results ∧
      ScanPaid jobs ys results work ∧
      (∃ bs : List (StoredBand S T H), (bs : Multiset _) = closedBands results ∧
        List.Forall₂ (Matches τ) bs ys) ∧
      TreeBill.Trace (reserve jobs []) (archiveReserve ys) ops ∧
      (∀ op ∈ ops, op.2 = opFee) ∧ ops.length = jobs.length + 2*decisions results ∧
      ops.length ≤ probes jobs ∧
      (∃ entries : List (PhaseEvent S T H × Point),
        (entries.map Prod.fst : Multiset _) = reportEvents results ∧ entries.length = decisions results ∧
        (∀ p ∈ entries, p.2 ∈ ClippedChain T ∅ ∧ p.2.1 ≤ p.1.pivot.p.1) ∧
        Mixed.Segment (jobs.map Job.z) ys
          (sliceUnits (entries.map measured).sum) (decisions results) work) ∧
      ∃ fresh batch rest, later = fresh ++ prior ∧
        TieBookWrapper.Split out.heap (Emit.eventHeap fresh) rest ∧
        Region rest base (DisjointCoreBack.dividers fresh ++ batch ++ ys.flatMap SiteData.ids) ∧
        2 * batch.length = 5 * fresh.length ∧
        (DisjointCoreBack.dividers fresh).Nodup ∧
        (fresh.map Event.slot).Disjoint (DisjointCoreBack.dividers fresh) ∧
        (∀ i ∈ DisjointCoreBack.dividers fresh, i ∈ rest) ∧
        ∃ phy, Region rest phy (batch ++ ys.flatMap SiteData.ids) ∧
          Region phy base (DisjointCoreBack.dividers fresh) ∧ ∀ item ∈ fresh,
            item.row 2 = .ptr item.query.sep ∧
              SymbolicBridgeSearch.SymSepRow phy item.query.sep item.query.z ∧ Refine.DividerAt h phy item := by
  have available : Available x sd τ h loc limit W initial jobs [] prior := available_of_routes (W:=W) data access exactRows init room cap inc prep live search
  have size : initial.size ≤ limit := by
    obtain ⟨⟨s,_,_,_,rfl,layout⟩,_⟩ := init
    have le := room.size layout
    change s.size ≤ limit
    unfold peak at cap
    omega
  have halt : jobs = [] → Halt initial := by
    rintro rfl
    obtain ⟨⟨_,_,_,_,rfl,_,_,_,_,cur,zero,_⟩,_⟩ := init
    rw [Halt,packScan.get,packScan.get,cur]
    exact zero.symm
  obtain ⟨out,ys,later,_,results,ops,work,run,audit,stop,seen,clean,suf,log,hd,reports,
    cols,bound,bill,parked,tr,price,num,le,priced,pay⟩ := scanLoop_runs data available size halt
      (init.2.2.mono init.region.keep) head
  obtain ⟨frame,ids,grow,count,done⟩ := seen.frame init
  have all := done.region.compose grow
  simp only [footprint,List.map_nil,List.nil_append,List.flatMap_nil] at all
  have nil : out.reg (primary (slot (arg 9))) = .nil := by
    obtain ⟨⟨_,_,_,_,rfl,_,_,_,_,_,zero,_⟩,_⟩ := done
    rw [packScan.get];exact zero
  refine ⟨out,ys,later,results,ops,work,ids,run,audit,stop,nil,all,by omega,clean,suf,log,hd,reports,
    cols,bound,bill,parked,tr,price,num,le,priced.ledger tr price num pay,
    ?_⟩
  obtain ⟨fresh,batch,rest,eq,sp,rows,len,nd,away,here,phy,sites,extra,read⟩ := seen.events_split init
  exact ⟨fresh,batch,rest,eq,sp,rows,len,nd,away,here,phy,sites,extra,
    fun _ m => by
      have ok := (read _ m).valid (fun _ _ rd => extra.keep _ _ (inc _ _ rd))
      exact ⟨ok.1,ok.2,read _ m⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
