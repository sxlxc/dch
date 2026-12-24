module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Solve
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Wire
public import DCH.Unified.Merger.PhysMergerImpl.Contact
import Mathlib.Tactic

/-! The marked search starts at the ends adjacent to the crossing. Its final positions determine valid directed bypasses in the full lanes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000


open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row bit)
open GuardWindowBridge Schedule CrossingWire DisjointCoreBack
open SymbolicBridgeSearch (directionSym_chain_agrees symBridgeTarget_of_eval symBridgeLoop_final_valid)
open MergerBands
open MergerReplace.Search (model atAddr)
open Bridge (Left Right Position Located ask)
variable {x : Data} {h : Heap} {pool : Finset Point} {b : Bool}
  {v c l r : Loc} {item : Event} {lane : List Loc}
  {A : Inputs} {τ : Params} {q : Edges} {H : Finset Shortcut}
  {k : ℕ} {z : CrossingWire.Item}

theorem answer {es : Entries} (valid : Schedule.Valid h pool es item) :
    ∃ i < item.query.A.length, ∃ j < item.query.B.length,
      contacts item = some (item.query.a i,item.query.b j) := by
  obtain ⟨_,ok⟩ := valid.search
  obtain ⟨_,r,_,_,hit⟩ := PhysMergerImpl.Phase.hit_runs ok
  obtain ⟨_,⟨_,_,a,d,ha,hd,lo,hi,den,i,j,_,goal,st⟩,dir⟩ := (ok.valid.and
    (directionSym_chain_agrees pool _ _ _ ok.ap ok.bp ok.zp)).exists
  have target := symBridgeTarget_of_eval ha hd lo hi (st.2.1.2.trans_le st.2.2.1)
    (st.2.2.2.2.1.2.trans_le st.2.2.2.2.2) goal (dir a d ha hd lo hi den)
  have last := symBridgeLoop_final_valid target st hit.loop
  refine ⟨_,last.1.2.trans_le last.2.2.1,_,last.2.2.2.1.2.trans_le last.2.2.2.2.2,?_⟩
  rw [contacts,hit.loop];rfl

theorem west_arc (src : Left (x.lane b) lane k) (mem : v ∈ lane) :
    ∃ a : Arc, a.Valid x false ∧ k = addr x a.lane a.src ∧ v.node = addr x a.lane a.dst := by
  obtain ⟨i,hi,rfl⟩ := src.spec
  obtain ⟨bound,at_⟩ := List.getElem?_eq_some_iff.mp hi
  have bi : i < (x.lane b).length := by simpa using bound
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hj
  refine ⟨⟨b,i,j⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · simpa [path,model] using bi
  · simpa [path,model] using (show j < (x.lane b).length by omega)
  · exact (show j ≤ i by omega)
  · simp [addr,nodes,atAddr,hi]
  rw [List.getElem_take]
  simp [addr,nodes,atAddr,show j < (x.lane b).length by omega]

theorem east_arc (src : Right (x.lane b) lane k) (mem : v ∈ lane) :
    ∃ a : Arc, a.Valid x true ∧ k = addr x a.lane a.src ∧ v.node = addr x a.lane a.dst := by
  obtain ⟨i,hi,rfl⟩ := src.spec
  obtain ⟨bound,at_⟩ := List.getElem?_eq_some_iff.mp hi
  have bi : i < (x.lane b).length := by simpa using bound
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_drop] at hj
  refine ⟨⟨b,i,i+j⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · simpa [path,model] using bi
  · simpa [path,model] using (show i+j < (x.lane b).length by omega)
  · exact Nat.le_add_right i j
  · simp [addr,nodes,atAddr,hi]
  rw [List.getElem_drop]
  simp [addr,nodes,atAddr,show i+j < (x.lane b).length by omega]

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
