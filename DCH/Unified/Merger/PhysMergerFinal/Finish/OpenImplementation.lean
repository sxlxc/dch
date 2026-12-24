module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFixedCost
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenStaged
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenIssue
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenWindowed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenProvisional
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenOwnerPlan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open DisjointCore DisjointCoreWindow

namespace Block.Opened
open EnclosedSpan.SweepEdges.SideRun

def openRate := Board.rate + Board.padFee

theorem openRate_pos : 1 ≤ openRate := by
  unfold openRate Board.rate
  omega

private theorem firm_plain {x : Data} (firm : FirmTrees x) (d : Bool) :
    ∀ z ∈ History.plain x d, Normal.Firm z.handle z.storage :=
  fun z mz => firm z (DisjointCoreCreate.Log.both (Data.mem_serial.mp (List.mem_filter.mp mz).1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/-- Run the expanded repair when one or both faces move. The same recorded
archive determines the machine output, the two search limits and the
publication certificate. -/
theorem implementation : Before.OpenCase Room openRate code fixedCost := by
  intro root I J K G u b flip p xs h f src out mid D k job a events div y initial final s
    elapsed work r left right q edit dir pkt memo entry actual held search opt cap moving
  have z := open_surface (M:=Room) (α:=99000) (β:=openRate + Before.price * 99100)
    q actual edit dir pkt entry held search
  obtain ⟨τ,v,sc,device,L,R,n,run,served,common⟩ :=
    z.launch (firm_plain held.1.2.2.2.2 b) moving.active moving.flags
      (seed q) (fun _ => .nil) (seed_eq q)
  obtain ⟨archive,us,vs,ctx,c,a',rim,name,pr,exp,ins,booked,sn,eqL,eqR,sp,dis⟩ :=
    z.publication served common
  -- Read the replacement limit through the saved pointer before cleanup.
  have fill := common.aligned (us ++ sc.us) (sc.vs ++ vs)
  have access := EnclosedSpan.accessible exp.outside actual edit fill (EnclosedSpan.from_served served)
  obtain ⟨pads,t,go,bankEq,rec_⟩ :=
    execute q sc device served.packet_ sp run actual edit access
  obtain ⟨w,sw,parts,limit,iv,active,circuit,cols,west,east,planned,start,local_⟩ :=
    exp.windowed pr.cells ins booked sn fill eqL eqR served rec_
  -- The geometric order fixes the interval for the owner and pointer repairs.
  have owners := exp.owners pr.cells ins booked sn fill sw iv.order z.contacts
  have safe : ∀ d i, w.limit d = .ptr i →
      ¬scalarTag job.ext i ∧ ∃ v ∈ job.data.lane d, v.addr = i := by
    rw [limit]
    exact Excursion.limit_safe a access rec_
  obtain ⟨u',pub,joined,done,recorded,outer,action,accept⟩ :=
    exp.issue pr.cells ins booked sn z opt served common eqL eqR sw parts iv active safe start owners
  -- Use exactly the registers and the heap produced by the executed routine.
  have ok := supply q sc device pads ctx left c a'.left a'.right pr.tape
    (by rw [pr.places];rfl) (by rw [pr.cells];exact served.edges) eqR sw iv.clear limit z.west
  have receipt := payment (I:=I) (J:=J) (xs:=xs) elapsed work q.time n b left right
  have give := wire (A:=ceiling (Before.caseSize Room fixedCost))
    (j:=inputs b left) q sc device pads ctx left right c actual edit pr memo search pub ok recorded
    receipt
    (by rw [joined,done]; exact a'.commit) accept
  rw [action] at give
  refine ⟨t,_,go,?_⟩
  rw [bankEq]
  unfold Before.caseInvariant openRate dest
  rw [show 100+99000 = (99100 : ℕ) by decide] at give
  exact give

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish
