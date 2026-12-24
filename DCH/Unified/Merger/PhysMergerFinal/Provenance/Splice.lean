module
public import DCH.Unified.Merger.PhysMergerFinal.Provenance.Links
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront.Lineage
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
open PointerBridgeSearch TaggedBridgeSearch
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : Full}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d dir : Bool} {v z : Loc} {o : OwnerRec} {i j : ℕ} {row : Row}

variable {allow : Loc → Prop} {ys : List Loc} {e : Option Endpoints} {mask : Masked}

theorem new_point (join : TaggedLane.ViewJoined h k g ys vs lo hi e allow)
    (reduce : Reduced mask (linked (g ∪ k) (pins lo) (pins hi) e) dst (data.lane d))
    (cur : v ∈ data.lane d) (new : v ∈ vs) :
    Safe x lo a.pivot hi d dst v := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem new
  have n := join.path.mem new
  have lt : l.length < (MergerReplace.Search.model (vs.map Loc.point)).length := by
    simp [MergerReplace.Search.model,eq]
  have rd := join.path.nodeRow _ lt
  have key : MergerReplace.Search.atAddr (vs.map Loc.node) l.length = v.node := by
    simp [MergerReplace.Search.atAddr,eq]
  rw [key,row_eq eq] at rd
  have link := join.ends.packet (h:=g ∪ k) (pre:=[]) (post:=[]) join.path.nd eq (TieBookWrapper.leftRead rd)
    (join.new_away n join.left) (join.new_away n join.right) (join.sep v new)
  have final := reduce v cur _ _ _ _ link
  intro row read dir i hit
  obtain rfl := Option.some.inj (final.symm.trans read)
  cases dir <;> simp [bypassField,thin,searchRow,linkWord] at hit

theorem surviving (join : TaggedLane.ViewJoined h k g (remaining x a.pivot) vs lo hi e allow)
    (reduce : Reduced (damageMask x a.pivot false tab ws) (linked (g ∪ k) (pins lo) (pins hi) e)
      dst (data.lane d))
    (logic : Logical x I K u) (chain : Tagged h (x.lane d) (x.jump d))
    (snap : Snapshot x lo a.pivot hi root ws) (graph : Graph x root base)
    (mp : a.pivot ∈ x.all) (cur : v ∈ data.lane d)
    (mem : v ∈ x.lane d) (ne : v ≠ a.pivot) :
    Safe x lo a.pivot hi d dst v := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read chain eq
  have moved := join.existing v (mem_remaining.mpr ⟨inAll mem,ne⟩) _ _ _ _ rd
  have final := reduce v cur _ _ _ _ moved
  have off := mt (nodeInj graph (inAll mem) mp).mp ne
  exact shifted logic chain snap mem (.inr off) rd final rfl (.inl rfl)

end DCH.Unified.Merger.SpineFront.Lineage
