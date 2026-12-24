module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Cell
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Contact.Bank} {site : SiteData} {p q l r : Word}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule


variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}


variable {r₀ : Scratch} {input : Triple} {events : List Event} {W : EdgeWindows S (discretize T H)}
  {B : ℕ} {pre : List Loc}

open Decode (Op Forest Inventory link)


open TieBookWrapper (Split)
variable {tail : List SiteData} {prior : List Event}
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
/-- Drain precisely the head job. Field nine is saved in a register outside
all three scan banks. The tail stays in the frame throughout the loop. -/
theorem cell_of_routes (data : Ribbon.Scanner x sd τ h S T H loc)
    (access : Ribbon.Locator x (!sd) τ loc)
    (reg : Region s.heap base (j.z.ids ++ tail.flatMap SiteData.ids))
    (work : Worklist s.heap (j.z::tail)) (head : s.reg (port 0) = .ptr j.z.addr)
    (zero : saved s (arg 9) = .nil) (log : Contact.Log base prior)
    (hd : saved s (Emit.source 3) = headE prior)
    (room : Space m [j] [])
    (cap : peak base m + (tail.flatMap SiteData.ids).length + 10 * probes [j] + 10 + 2*B ≤ limit)
    (inc : Seed.Contains h base) (prep : PreparedJobs x sd τ [j])
    (live : ProbeReady x sd τ h s j) (cur' : Straddles x sd τ s.heap j)
    (search : Bool → Update.Query)
    (available : Available x sd h τ s.heap j B)
    (a b : Contact.Bank) (z : Aux) (r₀ : Scratch) :
    ∃ out a' b' z' r' ys fresh results, ∃ entries : List (PhaseEvent S T H × Point), ∃ k batch rest phy os,
      cell.Runs (load s a b z r₀) (load out a' b' z' r')
        (k+6+extraRate*(1+B+decisions results)) limit ∧
      out.reg (port 0) = front (tail.map SiteData.addr) ∧ saved out (arg 9) = .nil ∧ Worklist out.heap tail ∧
      saved out (Emit.source 3) = headE (fresh ++ prior) ∧
      Contact.Log out.heap (fresh ++ prior) ∧ (∀ z ∈ ys, Clean out.heap z) ∧
      Reports W [j] results ∧ Emissions τ prior (fresh ++ prior) results ∧
      fresh.length ≤ 2 * decisions results ∧
      (∃ bs : List (StoredBand S T H), (bs : Multiset _) = closedBands results ∧
        List.Forall₂ (Refine.Matches τ) bs ys) ∧
      (entries.map Prod.fst : Multiset _) = reportEvents results ∧ entries.length = decisions results ∧
      (∀ p ∈ entries, Nearest p) ∧
      Mixed.Segment [j.z] ys (sliceUnits (entries.map measured).sum) (decisions results) k ∧
      Split out.heap (Emit.eventHeap fresh) rest ∧
      Region rest phy (batch ++ os.filterMap Op.spare ++ ys.flatMap SiteData.ids) ∧ 2 * batch.length = 5 * fresh.length ∧
      Region phy base (DisjointCoreBack.dividers fresh ++ tail.flatMap SiteData.ids) ∧
      (∀ i ∈ tail.flatMap SiteData.ids, out.heap.lookup i = s.heap.lookup i) ∧
      Decode.Reads out.heap (saved s (arg 3)) os ∧
      saved out (arg 3) = Decode.top os (saved s (arg 3)) ∧
      Forest τ W [j] os results ∧ os.length = 2 * decisions results + 1 ∧
      os.filterMap Op.parked = ys ∧ (os.map Op.addr).Nodup ∧
      (os.map Op.addr ⊆ batch ++ os.filterMap Op.spare ++ ys.flatMap SiteData.ids) ∧
      Decode.TwinRows x sd out.heap os batch ∧ Carries x sd [j] ys ∧
      ∀ item ∈ fresh, item.row 2 = .ptr item.query.sep ∧
        SymbolicBridgeSearch.SymSepRow phy item.query.sep item.query.z ∧ Refine.DividerAt h phy item := by
  obtain ⟨frame,first,others⟩ := reg.partition
  obtain ⟨⟨p,q,l,r,_,_,rd,_⟩,more⟩ := id work
  obtain ⟨init,present⟩ := detach_frame first rd work head zero (log.mono others.keep) live cur' a b
  have bound : peak frame m + 10 * probes [j] + 10 + 2*B ≤ limit := by
    unfold peak at cap ⊢
    rw [others.cardinality]
    omega
  have inside : Seed.Contains h frame := fun _ _ lk => others.keep _ _ (inc _ _ lk)
  obtain ⟨out,z',r',ys,fresh,rs,os,batch,entries,k,go,keep,nil,lg,link',forest,cols,parked,
    inv,num,eq,len,near,paid,carry⟩ :=
    indexed_runs data access init room bound inside prep (by rw [primaryState_pack];exact present)
      search (by rw [packScan.get];exact hd) (available.alone rd) W
      (Function.update z 0 (front (tail.map SiteData.addr))) r₀
  have rows := inv.rows
  obtain ⟨rest,phy,part,sites,extra,valid⟩ := Decode.split_events inside lg rows inv.dividers
  have kept (i) (m : i ∈ tail.flatMap SiteData.ids) : out.heap.lookup i = s.heap.lookup i := by
    have hit := (others.domain _).mpr (.inl m)
    exact (projected rows _ hit).symm.trans (projected first _ hit)
  have reads := inv.reads
  have ptr := inv.ptr
  obtain ⟨t,a',b',rfl⟩ := unpack out
  rw [Decode.link_pack] at reads ptr
  rw [Decode.link_pack] at ptr
  rw [packScan.get] at link' nil
  let w := front (tail.map SiteData.addr)
  let u := t.put (port 0) w
  have run : cell.Runs (load s a b z r₀) (load u a' b' z' r')
      (k+6+extraRate*(1+B+decisions rs)) limit := by
    have first_ := detach_runs (a:=a) (b:=b) (z:=z) (r₀:=r₀) head zero rd
    have last := restore_runs (s:=t) (a:=a') (b:=b') (r₀:=r') (w':=w) keep
    have sz : s.size ≤ limit := by
      have le := go.input_size
      change (s.heap.insert j.z.addr (siteRow j.z p q l r)).keys.card ≤ limit at le
      rwa [keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some rd)] at le
    exact (Routine.seq_runs guard first_ (Routine.seq_runs guard go last)).mono
      (by omega) (max_le sz (max_le le_rfl go.output_size))
  have same : saved u = saved t := by
    funext i
    simp [Fusion.reg_saved,u,Store.put,apart]
  have le := cols.bound
  rw [List.length_append] at le
  refine ⟨u,a',b',z',r',ys,fresh,rs,entries,k,batch,rest,phy,os,run,?_,?_,
    Phase.worklist_move more (fun _ m _ lk => (kept _ m).trans lk),
    ?_,lg,inv.clean,forest.reports,cols,by omega,parked.realized,
    eq,len,near,paid,part,sites,inv.length,extra.compose others,kept,reads,
    ?_,forest,by omega,inv.parked,inv.unique,inv.subset,inv.twins,carry,valid⟩
  · simp [u,w,Store.put]
  · rw [same];exact nil
  · rw [same];exact link'
  rw [same];exact ptr

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
