module

public import DCH.Unified.Merger.PhysMergerImpl.Seek
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)


open Search (atAddr model node first_eq)
open MergerInit (source)

theorem ordered {p : Point} {tag : Tag} {us vs : List TaggedPoint}
    (pre : ∃ a b, ∃ (ps : List Point), us = a :: b :: ps.map (fun q => TaggedPoint.mk q tag) ∧
      ∀ q ∈ ps, q.1 < p.1) :
    let A := model (us ++ ⟨p,tag⟩ :: vs)
    2 ≤ us.length ∧ (A.node us.length).point.pt.1 = p.1 ∧
    ∀ i, 2 ≤ i → i < us.length → (A.node i).point.pt.1 ≠ (A.node us.length).point.pt.1 := by
  intro A
  have eq : (A.node us.length).point.pt.1 = p.1 := by
    simp [A,model,node,List.getElem?_append_right]
  refine ⟨?_,eq,?_⟩
  · obtain ⟨_,_,_,rfl,_⟩ := pre; simp
  intro i start hi
  rw [eq]
  change (node _ i).pt.1 ≠ _
  rw [node,List.getElem?_append_left hi]
  obtain ⟨a,b,ps,rfl,lt⟩ := pre
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le start
  have hk : k < ps.length := by simp at hi;omega
  rw [Nat.add_comm 2]
  simpa [hk] using (lt ps[k] (List.getElem_mem ..)).ne

theorem cursor_runs {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {h g frame : Rows 10} {side : Bool} {p : Point} {s : Mem} {v : ℕ} {ls rs : List ℕ}
    {us vs : List TaggedPoint} {pool : Finset Point}
    (rep : PhysRep d dir I loc phi (h ∪ g)) (sep : h.Disjoint g)
    (chain : Bypass.Paired h (source I side) (ls ++ v :: rs))
    (rest : Rest d dir I loc phi side (ls ++ v :: rs) g)
    (left : ls.length = us.length) (old : source I side = us ++ ⟨p,Seed.label side⟩ :: vs)
    (pre : ∃ a b, ∃ (ps : List Point), us = a :: b :: ps.map (fun q => TaggedPoint.mk q (Seed.label side)) ∧
      ∀ q ∈ ps, q.1 < p.1)
    (heap : s.heap = h ∪ g ∪ frame) (dis : (h ∪ g).Disjoint frame)
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p)) (exposed : p ∈ I.visible)
    (base : DirStored10 d frame pool) (mem : p ∈ pool) :
    ∃ t, (seek side).Runs s t (5*us.length+3) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = .ptr v ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 := by
  have inc : Seed.Contains (h ∪ g) s.heap := fun _ _ lk => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  obtain ⟨i,x,u,ys,_,_,_,_,eq⟩ := rest.parts
  have hd : g.lookup dir = some (sideHeader side i (ls ++ v :: rs) ys) := eq ▸ Finmap.lookup_insert _
  have front : sideHeader side i (ls ++ v :: rs) ys (edge side) = .ptr (atAddr (ls ++ v :: rs) 0) := by
    cases side <;> simp +decide [sideHeader,header,directoryRow,edge,first_eq (show ls ++ v :: rs ≠ [] by simp)]
  obtain ⟨l,read,b⟩ := rep.locator_base p exposed
  obtain ⟨r,lk,xval,_⟩ := base.1 _ mem
  obtain ⟨j,hc⟩ := chain.onHeap (g:=s.heap) (fun _ _ rd =>
    inc _ _ ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)).trans rd))
  rw [old] at hc
  obtain ⟨start,eqX,order⟩ := ordered (vs:=vs) pre
  have hit : atAddr (ls ++ v :: rs) us.length = v := by
    rw [atAddr,List.getElem?_append_right left.le,← left,Nat.sub_self]; rfl
  rw [← hit]
  exact seek_runs hc (by simp [model]) start order top cur (inc _ _ (under sep hd)) front
    (inc _ _ read) b (heap ▸ under dis lk) (by rw [eqX,xval])

end Link

end DCH.Unified.Merger.PhysMergerImpl
