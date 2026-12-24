module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Jobs
public import DCH.Merger.EventSearch
public import DCH.Merger.BridgeSources
public import DCH.Merger.SourceTags
import Mathlib.Tactic

/-! A valid search supplies actual contact indices and their geometry for every sufficiently small perturbation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000


open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row bit)
open GuardWindowBridge Schedule DisjointCoreBack
open DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open SymbolicBridgeSearch (directionSym_chain_agrees symBridgeTarget_of_eval symBridgeLoop_final_valid)
open MergerBands
open MergerReplace.Search (model atAddr)
open Bridge (Left Right Position Located ask)
variable {x : Data} {h : Heap} {pool : Finset Point} {b : Bool}
  {v c l r : Loc} {item : Event} {lane : List Loc}
  {A : Inputs} {τ : Params} {q : Edges} {H : Finset Shortcut}
  {k : ℕ} {z : CrossingWire.Item}

open DisjointCoreWindow (TaggedLane.Tagged)
open Filter
variable {es : Entries}

open Bridge (align vals piece)
open MergerReplace.Search (node)
variable {answer : SearchResult} {L R : List Loc} {S T : Finset Point}

structure Solved (item : Event) (ans : SearchResult) (τ : Params) : Prop where
  pair : contacts item = some
    (item.query.a ans.final.left.atIndex,item.query.b ans.final.right.atIndex)
  left : ans.final.left.atIndex < item.query.A.length
  right : ans.final.right.atIndex < item.query.B.length
  den : item.query.z.denomNeZero τ
  geometry : Update.Contact item.query ans τ

theorem solved (valid : Schedule.Valid h pool es item) :
    ∀ᶠ t in levels, ∃ ans, Solved item ans t := by
  obtain ⟨_,ok⟩ := valid.search
  obtain ⟨_,r,_,_,hit⟩ := PhysMergerImpl.Phase.hit_runs ok
  filter_upwards [ok.valid,directionSym_chain_agrees pool _ _ _ ok.ap ok.bp ok.zp,
    hit.geometry] with t witness dir geom
  obtain ⟨_,_,a,d,ha,hd,lo,hi,den,i,j,_,goal,st⟩ := witness
  have target := symBridgeTarget_of_eval ha hd lo hi (st.2.1.2.trans_le st.2.2.1)
    (st.2.2.2.2.1.2.trans_le st.2.2.2.2.2) goal (dir a d ha hd lo hi den)
  have last := symBridgeLoop_final_valid target st hit.loop
  refine ⟨r,?_,last.1.2.trans_le last.2.2.1,last.2.2.2.1.2.trans_le last.2.2.2.2.2,den,geom⟩
  rw [contacts,hit.loop];rfl

theorem vals_sub (chain : ChainAt lane τ S) (sub : L.Sublist lane) :
    (vals L τ).toFinset ⊆ S := by
  intro z m
  rw [←chain.full,List.mem_toFinset]
  exact (sub.map (Loc.eval τ)).subset (List.mem_toFinset.mp m)

theorem include_left (rows : ∀ d, SpineFront.LaneRows h d (x.lane d))
    (tag : ∀ d, DisjointCoreWindow.TaggedLane.Tagged h (x.lane d) (x.jump d))
    (src : v ∈ x.all) (chain : ChainAt (x.lane b) τ S)
    (left : Left (x.lane b) L v.node)
    {p : Point} (m : p ∈ S) (bound : p.1 ≤ (v.eval τ).1) :
    p ∈ (vals L τ).toFinset := by
  obtain ⟨j,hj,rfl⟩ := chain.all m
  obtain ⟨i,hi,rfl⟩ := left.spec
  obtain ⟨len,eq⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.getElem_map] at eq
  have bi : i < (x.lane b).length := by simpa using len
  have same := same_node rows tag (inAll (List.getElem_mem bi)) src eq
  rw [←same] at bound
  have le : j ≤ i := le_of_not_gt fun gt => (chain.lt bi hj gt).not_ge bound
  apply List.mem_toFinset.mpr
  apply List.mem_map_of_mem
  apply List.mem_iff_getElem.mpr
  exact ⟨j,by simp;omega,by rw [List.getElem_take]⟩

theorem include_right (rows : ∀ d, SpineFront.LaneRows h d (x.lane d))
    (tag : ∀ d, DisjointCoreWindow.TaggedLane.Tagged h (x.lane d) (x.jump d))
    (src : v ∈ x.all) (chain : ChainAt (x.lane b) τ S)
    (right : Right (x.lane b) R v.node)
    {p : Point} (m : p ∈ S) (bound : (v.eval τ).1 ≤ p.1) :
    p ∈ (vals R τ).toFinset := by
  obtain ⟨j,hj,rfl⟩ := chain.all m
  obtain ⟨i,hi,rfl⟩ := right.spec
  obtain ⟨len,eq⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.getElem_map] at eq
  have bi : i < (x.lane b).length := by simpa using len
  have same := same_node rows tag (inAll (List.getElem_mem bi)) src eq
  rw [←same] at bound
  have le : i ≤ j := le_of_not_gt fun gt => (chain.lt hj bi gt).not_ge bound
  apply List.mem_toFinset.mpr
  apply List.mem_map_of_mem
  apply List.mem_iff_getElem.mpr
  refine ⟨j-i,by rw [List.length_drop];omega,?_⟩
  rw [List.getElem_drop]
  simp [Nat.add_sub_of_le le]

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
