module
public import DCH.Unified.Merger.SpineCore.Locators
public import DCH.Unified.Merger.DisjointCoreWindow.LiveWrite
import Mathlib.Tactic

/-! The owner index gives a three-read path from every actual jump target
to its site header, even when the locator cache has no payload anchor. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row)
open scoped Classical

variable {x : Data} {base g h : Heap} {r : ℕ} {tab : IncidentTable}
  {v : Loc} {z : SiteData} {o : OwnerRec} {d b : Bool} {i j : ℕ}

theorem direct (free : x.Unanchored) (own : z.owner = some o) (b d : Bool) :
    x.discoverable b (o.dst d) z :=
  .inr ⟨free,o,own,by cases d <;> simp [OwnerRec.dst]⟩

/-- The contact ports on a mounted locator are distinct from cache field
seven. The final read uses the owner record's back pointer. -/
theorem owner_path (live : LiveGraph x r base g tab) (ov : SpineOverlay x g h)
    (mem : z ∈ x.both) (own : z.owner = some o) (mv : v ∈ x.all) (eq : v = o.dst d) :
    ∃ p q u : Row, h.lookup v.addr = some p ∧ p 6 = .ptr (tab v).addr ∧
      h.lookup (tab v).addr = some q ∧ q (if d then 1 else 0) = .ptr o.addr ∧
      h.lookup o.addr = some u ∧ u 5 = .ptr z.addr := by
  obtain ⟨⟨p,rd,_,index,_⟩,q,row,left,right⟩ := Extract.vertex live ov mv
  obtain ⟨_,owner,_⟩ := liveOwner live mem own
  obtain ⟨u,lk,back⟩ := ov.read owner
  refine ⟨p,q,u,rd,index,row,?_,lk,back 5 (by decide)⟩
  have seen : o ∈ DisjointCoreFront.owners x := List.mem_filterMap.mpr ⟨z,mem,own⟩
  have hit : o.addr ∈ (byContact x v d).image OwnerRec.addr :=
    Finset.mem_image.mpr ⟨o,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr seen,eq.symm⟩,rfl⟩
  have found := live.owners _ mv
  cases d
  · rw [← found.left] at hit
    have ok : (tab v).contactLeft = some o.addr := Option.mem_toFinset.mp hit
    change q 0 = _
    rw [left,ok]
    rfl
  rw [← found.right] at hit
  have ok : (tab v).contactRight = some o.addr := Option.mem_toFinset.mp hit
  change q 1 = _
  rw [right,ok]
  rfl

theorem jump_path (live : LiveGraph x r base g tab) (ov : SpineOverlay x g h)
    (ok : x.Bypasses) (jump : x.jump b i d = some j) :
    ∃ z ∈ x.both, ∃ o ∈ z.owner, ∃ v, (x.lane b)[j]? = some v ∧
      ∃ p q u : Row, h.lookup v.addr = some p ∧ p 6 = .ptr (tab v).addr ∧
        h.lookup (tab v).addr = some q ∧ q (if d then 1 else 0) = .ptr o.addr ∧
        h.lookup o.addr = some u ∧ u 5 = .ptr z.addr := by
  obtain ⟨z,m,o,n,_,_,_,_,target⟩ := ok _ _ _ _ jump
  exact ⟨z,m,o,n,_,target,owner_path live ov m n (inAll (List.mem_of_getElem? target)) rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
