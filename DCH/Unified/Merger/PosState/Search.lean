module

public import DCH.Unified.Merger.PosState.Structural
public import DCH.Unified.Merger.PosState.Uniform
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open PointerBridgeSearch SymbolicBridgeSearch SearchProof
open SiteWorklistFast (FastSite)

variable {a b : ℕ → ℕ} {A B : SymSearchChain} {j k : Links} {h g raw : Rows 10}
    {xs ys : List Site} {d : Directory} {dir root phi credit : ℕ} {I : Inputs}
    {loc : LocatorTable} {owned : Rows 10} {x y : FastSite}

theorem masked_chain (o : DirectLinks.Overlay raw h xs) (p : PtrChainStored raw a A j)
    (len : 2 ≤ A.length) : PtrChainStored h a A j := by
  refine ⟨p.toLayout,?_⟩
  intro i hi
  refine (o.outside _ ?_).trans (p.nodeRow i hi)
  intro m
  obtain ⟨z,mz,e⟩ := List.mem_flatMap.mp m
  obtain ⟨r,v,_,_,tag,lr,lv⟩ := o.back z mz
  have rd := p.nodeRow i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e
  · rw [e,lr] at rd
    have eq := congrFun (Option.some.inj rd) 2
    change r 2 = .scalar _ at eq
    rw [tag] at eq
    contradiction
  rw [e,lv] at rd
  by_cases z : i = 0
  · have eq := congrFun (Option.some.inj rd) 4
    change Word.nil = (if i+1 = A.length then .nil else .ptr _) at eq
    rw [ite_eq_right (show i+1 ≠ A.length by omega)] at eq
    contradiction
  have eq := congrFun (Option.some.inj rd) 3
  change Word.nil = (if i = 0 then .nil else .ptr _) at eq
  rw [ite_eq_right z] at eq
  contradiction

theorem Inventory.search (inv : Inventory d dir I loc phi owned root credit h g xs ys x y)
    (p : PtrChainStored h a A j) (frame : Rows 10) : Readable (owned ∪ frame) a A j := by
  refine ⟨p.toLayout,?_⟩
  intro i hi
  have rd := p.nodeRow i hi
  have live : a i ∈ g := by
    rw [← Finmap.mem_keys,inv.reverse.keys]
    exact Finmap.mem_of_lookup_eq_some rd
  have ne : a i ≠ dir := fun e => inv.fresh (e ▸ live)
  rw [inv.eq,Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr live)),
    Finmap.lookup_insert_of_ne _ ne]
  by_cases m : a i ∈ (xs++ys).map Site.node
  · obtain ⟨z,mz,e⟩ := List.mem_map.mp m
    obtain ⟨r,l,u⟩ := inv.reverse.write z mz
    rw [e,rd] at l
    obtain rfl := Option.some.inj l
    exact ⟨_,e ▸ u⟩
  rw [inv.reverse.other _ m,rd]
  exact ⟨ptrRow a A j i 7,by rw [Function.update_eq_self]⟩

def SearchLane (heap : Rows 10) (I : Inputs) (side : Bool) (zs : List Site) :=
  ∃ i j k l jump, Readable heap (Search.atAddr (i::j::zs.map Site.node ++ [k,l]))
    (Search.model (MergerInit.source I side)) jump ∧
    PhysMergerImpl.Link.Reciprocal (MergerInit.source I side).length jump

theorem Inventory.searchLane (inv : Inventory d dir I loc phi owned root credit h g xs ys x y)
    (o : DirectLinks.Overlay raw h (xs++ys)) {side : Bool} {zs : List Site}
    (lane : Lane raw I side zs) (frame : Rows 10) : SearchLane (owned ∪ frame) I side zs := by
  obtain ⟨f,i,j,k,l,sub,p⟩ := lane.search
  obtain ⟨jump,st,recip⟩ := p.arcs
  have rd : PtrChainStored raw _ _ _ :=
    ⟨st.toLayout,fun _ hi => sub _ _ (st.nodeRow _ hi)⟩
  refine ⟨i,j,k,l,jump,inv.search (masked_chain o rd ?_) frame,recip⟩
  cases side <;> simp [Search.model,MergerInit.source,PerturbBridge.west,
    PerturbBridge.east,PerturbBridge.wrap]

theorem Inventory.reverse_read (inv : Inventory d dir I loc phi owned root credit h g xs ys x y)
    (z : Site) (m : z ∈ xs ++ ys) (frame : Rows 10) :
    ∃ r, (owned ∪ frame).lookup z.node = some r ∧ r 7 = .ptr z.addr ∧
      r 8 = .nil ∧ r 9 = .nil := by
  obtain ⟨r,l,u⟩ := inv.reverse.write z m
  have live := Finmap.mem_of_lookup_eq_some u
  have ne : z.node ≠ dir := fun e => inv.fresh (e ▸ live)
  rw [inv.eq,Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr live)),
    Finmap.lookup_insert_of_ne _ ne,u]
  obtain ⟨_,o,left,right⟩ := inv.view.lanes
  rw [o.outside _ (inv.view.outside z m)] at l
  rcases List.mem_append.mp m with ml|mr
  · obtain ⟨_,rd,_,_,clean⟩ := (lane_nodes left).2 _ ml
    obtain rfl := Option.some.inj (rd.symm.trans l)
    exact ⟨_,rfl,rfl,clean⟩
  obtain ⟨_,rd,_,_,clean⟩ := (lane_nodes right).2 _ mr
  obtain rfl := Option.some.inj (rd.symm.trans l)
  exact ⟨_,rfl,rfl,clean⟩

end DCH.Unified.Merger.PosState
