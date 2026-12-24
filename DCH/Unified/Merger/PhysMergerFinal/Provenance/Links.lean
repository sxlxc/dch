module
public import DCH.Unified.Merger.PhysMergerFinal.Provenance.Begin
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

def Origin (x : Data) (lo p hi : Loc) (d : Bool) (v : Loc) (dir : Bool) (j : ℕ) :=
  ∃ o ∈ DisjointCoreFront.owners x, o ∉ damageOwners x lo p hi ∧
    v = o.src dir ∧ j = (o.dst dir).node ∧ o.dst dir ∈ x.lane d ∧
    ∃ i k, x.jump d i dir = some k

def Safe (x : Data) (lo p hi : Loc) (d : Bool) (g : Heap) (v : Loc) :=
  ∀ row, g.lookup v.node = some row → ∀ dir i, row (bypassField dir) = .ptr i →
    Origin x lo p hi d v dir i

theorem incident (src : o.src dir = v) (mem : o ∈ DisjointCoreFront.owners x) :
    o ∈ damageOwners x lo v hi := by
  have mark : o ∈ bySource x v dir := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,src⟩
  apply Finset.mem_union_right
  cases dir
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ mark)
  exact Finset.mem_union_right _ (Finset.mem_union_left _ mark)

theorem old_link (logic : Logical x I K u) (chain : Tagged h (x.lane d) (x.jump d))
    (snap : Snapshot x lo a.pivot hi root ws) (mv : v ∈ x.lane d)
    (live : flip = true ∨ v.node ≠ a.pivot.node)
    (rd : h.lookup v.node = some row)
    (ptr : thin (damageMask x a.pivot flip tab ws) v (bypassField dir) (row (bypassField dir)) =
      .ptr j) : Origin x lo a.pivot hi d v dir j := by
  unfold thin at ptr
  split at ptr
  · contradiction
  next off =>
    obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp mv
    have lt : i < (path x d).length := by simpa [path_length,DisjointCoreFront.nodes] using hi'
    have lk := chain.nodeRow i lt
    change h.lookup (addr x d i) = _ at lk
    rw [show addr x d i = _ from at_node hi',rd] at lk
    obtain rfl := Option.some.inj lk
    have dest : linkWord (addr x d) (x.jump d i dir) = .ptr j := by cases dir <;> exact ptr
    cases e : x.jump d i dir with
    | none => simp [e,linkWord] at dest
    | some n =>
      obtain ⟨s,m,o,own,_,_,_,src,dst⟩ := logic.bypasses _ _ _ _ e
      obtain ⟨nn,eq⟩ := List.getElem?_eq_some_iff.mp dst
      rw [List.getElem?_eq_getElem hi'] at src
      have same := Option.some.inj src
      rw [e,linkWord,show addr x d n = _ from at_node nn,eq] at dest
      refine ⟨o,List.mem_filterMap.mpr ⟨s,m,own⟩,?_,same,(Word.ptr.inj dest).symm,
        List.mem_of_getElem? dst,i,n,e⟩
      intro mo
      rw [same] at live off
      exact off (snap.clear tab mo dir live)

theorem shifted (logic : Logical x I K u) (chain : Tagged h (x.lane d) (x.jump d))
    (snap : Snapshot x lo a.pivot hi root ws) (mv : v ∈ x.lane d)
    (live : flip = true ∨ v.node ≠ a.pivot.node) {l r l' r' u w : Word}
    (rd : h.lookup v.node = some (searchRow v l r u w))
    (rw : g.lookup v.node = some (searchRow z l' r'
      (thin (damageMask x a.pivot flip tab ws) z 5 u)
      (thin (damageMask x a.pivot flip tab ws) z 6 w)))
    (same : z.node = v.node) (change : z = v ∨ v = a.pivot) :
    Safe x lo a.pivot hi d g z := by
  intro row read dir i hit
  rw [same,rw] at read
  obtain rfl := Option.some.inj read
  have found := old_link (tab:=tab) logic chain snap mv live rd (dir:=dir) (j:=i) (by
    cases dir <;> simpa [thin,searchRow,bypassField,same] using hit)
  rcases change with rfl|rfl
  · exact found
  obtain ⟨o,m,n,eq,_⟩ := found
  exact (n (incident eq.symm m)).elim

end DCH.Unified.Merger.SpineFront.Lineage
