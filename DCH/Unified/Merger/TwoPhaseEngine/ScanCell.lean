module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanResume
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine.Stationary
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay GuardWindowBridge Schedule
open TieBookWrapper (Heap Split)
open scoped Classical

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
    ∃ out ys fresh results, ∃ entries : List (PhaseEvent S T H × Point), ∃ k batch rest phy,
      runCell.Runs (extend (packScan s a b) old) out (k+6) limit ∧
      SweepAudit runCell (extend (packScan s a b) old) out (k+6) limit ∧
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
      Region rest phy (batch ++ ys.flatMap SiteData.ids) ∧ 2 * batch.length = 5 * fresh.length ∧
      Region phy base (DisjointCoreBack.dividers fresh ++ tail.flatMap SiteData.ids) ∧
      (∀ i ∈ tail.flatMap SiteData.ids, out.heap.lookup i = s.heap.lookup i) ∧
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
  obtain ⟨out,ys,later,rs,_,k,_,go,_,_,nil,rows,_,clean,_,lg,link,reports,cols,num,_,parked,
    _,_,_,_,⟨entries,eq,len,starts,paid⟩,fresh,batch,rest,rfl,part,_,size,_,_,_,phy,sites,extra,valid⟩ :=
    scan_of_routes (W:=W) data access exactRows init room bound inside prep
      (by rw [primaryState_pack];exact present) search (by rw [packScan.get];exact hd)
  obtain ⟨run,audit,pos⟩ := runCell_runs head zero rd old go
  have kept (i) (m : i ∈ tail.flatMap SiteData.ids) : out.heap.lookup i = s.heap.lookup i := by
    have hit := (others.domain _).mpr (.inl m)
    exact (projected rows _ hit).symm.trans (projected first _ hit)
  rw [List.length_append] at num
  exact ⟨_,ys,fresh,rs,entries,k,batch,rest,phy,run,audit,pos,(restore (apart _ _)).trans nil,
    Phase.worklist_move more (fun _ m _ lk => (kept _ m).trans lk),
    (restore (apart _ _)).trans link,lg,clean,reports,cols,by omega,parked,
    eq,len,starts,paid,part,sites,size,extra.compose others,kept,valid⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine.Stationary
