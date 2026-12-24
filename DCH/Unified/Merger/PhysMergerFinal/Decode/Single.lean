module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Cell
import Mathlib.Tactic

/-! Drain one head job and return its turn records, each at a unique
address in the fresh payload. All other queued sites are preserved. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open MergerCharges CertRefine Refine.Stationary
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s : State} {j : Job S T H} {x : Data} {h base : Heap} {loc : Point → Loc}
  {tail : List SiteData} {prior : List Event} {m limit : ℕ}
  {W : EdgeWindows S (discretize T H)}

private theorem restore {out : Triple} {w : Word} {i : Fin R_tp} (ne : i ≠ port 0) :
    (resume out w).reg (Fin.castAdd 1 (primary i)) = out.reg (primary i) := by
  have diff : Fin.castAdd 1 (primary i) ≠ cur := by
    intro e
    have h := congrArg Fin.val e
    exact ne (Fin.ext h)
  simp only [resume,Store.put,Function.update_of_ne diff]
  exact Banks.left_reg ..

/-- Drain precisely the head job. Field nine is saved in a register outside
all three scan banks. The tail stays in the frame throughout the loop. -/
theorem cell_of_routes (data : ScanData x sd τ h S T H loc)
    (access : Contact.AccessPath x (!sd) h τ T H loc)
    (exactRows : PinnedLane.Explicit x h (!sd))
    (reg : Region s.heap base (j.z.ids ++ tail.flatMap SiteData.ids))
    (work : Worklist s.heap (j.z::tail)) (head : s.reg (port 0) = .ptr j.z.addr)
    (zero : saved s (arg 9) = .nil) (log : Contact.Log base prior)
    (hd : saved s (Emit.source 3) = headE prior)
    (room : Space m [j] [])
    (cap : peak base m + (tail.flatMap SiteData.ids).length + 9 * probes [j] + 9 ≤ limit)
    (inc : Seed.Contains h base) (prep : PreparedJobs x sd τ [j])
    (live : ProbeReady x sd τ h s j) (cur' : Straddles x sd τ s.heap j)
    (search : Bool → Update.Query)
    (a b : Contact.Bank) (old : Word) :
    ∃ out ys fresh results, ∃ entries : List (PhaseEvent S T H × Point), ∃ k batch rest phy os,
      markedCell.Runs (extend (packScan s a b) old) out (k+6) limit ∧
      SweepAudit markedCell (extend (packScan s a b) old) out (k+6) limit ∧
      out.reg cur = front (tail.map SiteData.addr) ∧ out.reg stop = .nil ∧ Worklist out.heap tail ∧
      out.reg (Fin.castAdd 1 (primary (slot (Emit.source 3)))) = headE (fresh ++ prior) ∧
      Contact.Log out.heap (fresh ++ prior) ∧ (∀ z ∈ ys, Clean out.heap z) ∧
      Reports W [j] results ∧ Emissions τ prior (fresh ++ prior) results ∧
      fresh.length ≤ 2 * decisions results ∧
      (∃ bs : List (StoredBand S T H), (bs : Multiset _) = closedBands results ∧
        List.Forall₂ (Matches τ) bs ys) ∧
      (entries.map Prod.fst : Multiset _) = reportEvents results ∧ entries.length = decisions results ∧
      (∀ p ∈ entries, p.2 ∈ ClippedChain T ∅ ∧ p.2.1 ≤ p.1.pivot.p.1) ∧
      Mixed.Segment [j.z] ys (sliceUnits (entries.map measured).sum) (decisions results) k ∧
      Split out.heap (Emit.eventHeap fresh) rest ∧
      Region rest phy (batch ++ os.filterMap Op.spare ++ ys.flatMap SiteData.ids) ∧ 2 * batch.length = 5 * fresh.length ∧
      Region phy base (DisjointCoreBack.dividers fresh ++ tail.flatMap SiteData.ids) ∧
      (∀ i ∈ tail.flatMap SiteData.ids, out.heap.lookup i = s.heap.lookup i) ∧
      Reads out.heap (saved s (arg 3)) os ∧
      out.reg (Fin.castAdd 1 (primary (slot (arg 3)))) = top os (saved s (arg 3)) ∧
      Forest τ W [j] os results ∧ os.length = 2 * decisions results + 1 ∧
      os.filterMap Op.parked = ys ∧ (os.map Op.addr).Nodup ∧
      (os.map Op.addr ⊆ batch ++ os.filterMap Op.spare ++ ys.flatMap SiteData.ids) ∧
      TwinRows x sd out.heap os batch ∧
      ∀ item ∈ fresh, item.row 2 = .ptr item.query.sep ∧
        SymbolicBridgeSearch.SymSepRow phy item.query.sep item.query.z ∧ Refine.DividerAt h phy item := by
  obtain ⟨frame,first,others⟩ := reg.partition
  obtain ⟨⟨p,q,l,r,_,_,rd,_⟩,more⟩ := id work
  obtain ⟨init,present⟩ := detach_frame first rd work head zero (log.mono others.keep) live cur' a b
  have bound : peak frame m + 9 * probes [j] + 9 ≤ limit := by
    unfold peak at cap ⊢
    rw [others.cardinality]
    omega
  have inside : Seed.Contains h frame := fun _ _ lk => others.keep _ _ (inc _ _ lk)
  obtain ⟨out,ys,fresh,rs,ops,k,os,batch,total,go,_,nil,lg,link,forest,cols,parked,
    tr,fees,count,_,priced,run,rows,size,clean,divs,reads,ptr,num,sites_,nodup,mem,twins⟩ :=
    scanLoop_runs (W:=W) data access exactRows init room bound inside prep
      (by rw [primaryState_pack];exact present) search (by rw [packScan.get];exact hd)
  obtain ⟨entries,eq,len,starts,paid⟩ := ledger priced tr fees count run
  obtain ⟨rest,phy,part,sites,extra,valid⟩ := split_events inside lg rows divs
  obtain ⟨run,audit,pos⟩ := markedCell_runs head zero rd old go
  have kept (i) (m : i ∈ tail.flatMap SiteData.ids) : out.heap.lookup i = s.heap.lookup i := by
    have hit := (others.domain _).mpr (.inl m)
    exact (projected rows _ hit).symm.trans (projected first _ hit)
  have le := cols.bound
  rw [List.length_append] at le
  rw [packScan.get] at reads ptr
  rw [count,List.length_singleton] at num
  exact ⟨_,ys,fresh,rs,entries,k,batch,rest,phy,os,run,audit,pos,(restore (apart _ _)).trans nil,
    Phase.worklist_move more (fun _ m _ lk => (kept _ m).trans lk),
    (restore (apart _ _)).trans link,lg,clean,forest.reports,cols,by omega,parked.realized,
    eq,len,starts,paid,part,sites,size,extra.compose others,kept,reads,
    (restore (apart _ _)).trans ptr,forest,by omega,sites_,nodup,mem,twins,valid⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
