module
public import DCH.Unified.Merger.SpineFront.OwnerEditRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath TaggedLane
open FingerTree24Mut (Step)
variable {x : Data} {base g h k f : Heap} {root : ℕ} {tab : IncidentTable}
  {p : Loc} {flip : Bool} {s : State} {ws : Port → Word} {ds : List Job} {d : Job}
  {o : OwnerRec} {z : SiteData} {v : Loc} {ys : List ℕ}
open PointerBridgeSearch TaggedBridgeSearch
variable {lo hi : Loc} (snap : Snapshot x lo p hi root ws)

abbrev damageMask (x : Data) (p : Loc) (flip : Bool) (tab : IncidentTable) (ws : Port → Word) :=
  effects x p flip tab ws (jobs slots)

include snap
theorem Snapshot.clear (tab : IncidentTable) (mo : o ∈ damageOwners x lo p hi)
    (direction : Bool) (alive : flip = true ∨ (o.src direction).node ≠ p.node) :
    damageMask x p flip tab ws (o.src direction).node (bypassField direction) := by
  have mem : o ∈ owners x := by
    simp only [damageOwners,incidentOwners,crossingOwners,bySource,byContact,
      Finset.mem_union,Finset.mem_filter,List.mem_toFinset] at mo
    tauto
  obtain ⟨y,my,own⟩ := List.mem_filterMap.mp mem
  obtain ⟨j,m,e⟩ := List.mem_map.mp ((snap.image _).mpr
    (ownerSites_iff.mpr ⟨y,my,o,own,mo,rfl⟩))
  cases direction
  · exact ⟨⟨j,2,true⟩,List.mem_flatMap.mpr ⟨_,m,by simp⟩,y,my,e,o,own,alive,rfl,rfl⟩
  exact ⟨⟨j,3,true⟩,List.mem_flatMap.mpr ⟨_,m,by simp⟩,y,my,e,o,own,alive,rfl,rfl⟩

theorem Snapshot.slots_clear (tab : IncidentTable) (mo : o ∈ damageOwners x lo p hi)
    (col : Fin 4) (alive : flip = true ∨ (![o.left,o.right,o.leftSrc,o.rightSrc] col).node ≠ p.node) :
    damageMask x p flip tab ws (tab (![o.left,o.right,o.leftSrc,o.rightSrc] col)).addr
      (Fin.castAdd 6 col) := by
  have mem : o ∈ owners x := by
    simp only [damageOwners,incidentOwners,crossingOwners,bySource,byContact,
      Finset.mem_union,Finset.mem_filter,List.mem_toFinset] at mo
    tauto
  obtain ⟨y,my,own⟩ := List.mem_filterMap.mp mem
  obtain ⟨j,m,e⟩ := List.mem_map.mp ((snap.image _).mpr (ownerSites_iff.mpr ⟨y,my,o,own,mo,rfl⟩))
  exact ⟨⟨j,col,false⟩,List.mem_flatMap.mpr ⟨_,m,by fin_cases col <;> simp⟩,y,my,e,o,own,alive,rfl,rfl⟩

theorem Snapshot.incoming {I : Inputs} {K : Finset Point} {u : Name} {b : Bool}
    (tab : IncidentTable) (graph : Graph x root base) (logic : Logical x I K u)
    (mp : p ∈ x.all) (mv : v ∈ x.lane b) (ne : v.node ≠ p.node)
    (chain : Tagged h (x.lane b) (x.jump b)) {row : Row} (rd : h.lookup v.node = some row)
    (dir : Bool) (hit : row (bypassField dir) = .ptr p.node) :
    damageMask x p false tab ws v.node (bypassField dir) := by
  obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp mv
  have lt : i < (path x b).length := by simpa [path_length,DisjointCoreFront.nodes] using hi'
  have lk := chain.nodeRow i lt
  change h.lookup (addr x b i) = _ at lk
  rw [show addr x b i = _ from at_node hi',rd] at lk
  obtain rfl := Option.some.inj lk
  have dest : linkWord (addr x b) (x.jump b i dir) = .ptr p.node := by cases dir <;> exact hit
  cases e : x.jump b i dir with
  | none => simp [e,linkWord] at dest
  | some n =>
    rw [e,linkWord] at dest
    have len : n < (path x b).length := (chain.directed i lt dir n e).1
    have nn : n < (x.lane b).length := by simpa [path_length,DisjointCoreFront.nodes] using len
    have same := Word.ptr.inj dest
    rw [show addr x b n = _ from at_node nn] at same
    have pos := (nodeInj graph (inAll (b:=b) (List.getElem_mem nn)) mp).mp same
    obtain ⟨o,mo,src,_⟩ := incident_of_jump logic e (List.getElem?_eq_some_iff.mpr ⟨nn,pos⟩)
    rw [List.getElem?_eq_getElem hi'] at src
    rw [Option.some.inj src] at ne ⊢
    exact snap.clear tab (Finset.mem_union_left _ mo) dir (.inr ne)

end Crossing

end DCH.Unified.Merger.SpineFront
