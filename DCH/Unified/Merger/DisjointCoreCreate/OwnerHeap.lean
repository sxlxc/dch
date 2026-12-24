module
public import DCH.Unified.Merger.DisjointCoreCreate.MakeOwner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split emptySep)
namespace Bridge

variable {g h k f : Heap} {z : SiteData} {o : OwnerRec} {u v : Loc}

theorem Added.emptyTree {n} (a : Added f k n z o u v) :
    (∃ c, SplitterFast.fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage) ∧
    siteReserve z = 0 := by
  obtain ⟨_,empty,keys,ptr,storage,phi⟩ := a.closed
  refine ⟨⟨CertRefine.SplitterIO.allBoth _,.inl ⟨ptr,?_,phi,storage⟩⟩,?_⟩
  · simp [SiteData.entries,keys]
  have zero (r w p : ℕ) (xs : List Loc) (a : p = 0) (b : xs = []) :
      r*p + w*xs.length = 0 := by simp [a,b]
  exact zero rate_sp I_walk _ _ phi empty

theorem Added.isolated (a : Added f k none z o u v) (owner : z.owner = some o) :
    ∃ r, Split k r f ∧ sites.owns (.ptr z.addr) r ∧ Inventory r z.ids := by
  obtain ⟨g,h,d,e,gf,hgf,fr,_,_,out⟩ := a.rows
  obtain ⟨hg,hf⟩ := rows_disjoint_union_right.mp hgf
  let site := siteRow z .nil .nil
  let leaf_ := single o.addr (ownerRow o z.addr)
  let head := single z.addr site
  have zi : z.addr ∉ h ∪ g := by simp at fr ⊢;tauto
  have zf : z.addr ∉ f := fun m => fr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr m))))
  have ds : (h ∪ g).Disjoint head := rows_disjoint_comm (single_disjoint zi)
  have eq : ((h ∪ (g ∪ f)).insert z.addr site) = h ∪ (g ∪ (head ∪ f)) := by
    have move : (h ∪ (g ∪ f)).insert z.addr site = head ∪ (h ∪ (g ∪ f)) := by
      unfold head single;rw [← Finmap.insert_union,Finmap.empty_union]
    rw [move,← Finmap.union_assoc (s₁:=h),← Finmap.union_assoc,rows_union_comm
      (rows_disjoint_comm ds),Finmap.union_assoc,Finmap.union_assoc]
  change Split k leaf_ ((h ∪ (g ∪ f)).insert z.addr site) at out
  rw [eq] at out
  obtain ⟨lh,lgf⟩ := rows_disjoint_union_right.mp out.sep
  obtain ⟨lg,lf⟩ := rows_disjoint_union_right.mp lgf
  obtain ⟨ls,lf'⟩ := rows_disjoint_union_right.mp lf
  have child : (g ∪ (h ∪ leaf_)).Disjoint head :=
    rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_left.mp ds).2,
      rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_left.mp ds).1,ls⟩⟩
  have hl := rows_disjoint_comm lh
  have gl := rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hg,rows_disjoint_comm lg⟩
  refine ⟨(g ∪ (h ∪ leaf_)) ∪ head,⟨?_,?_⟩,?_,?_⟩
  · rw [out.eq,← Finmap.union_assoc (s₁:=h),rows_union_comm hg,
      ← Finmap.union_assoc (s₁:=leaf_),
      rows_union_comm (rows_disjoint_union_right.mpr ⟨lg,lh⟩)]
    simp only [Finmap.union_assoc]
  · exact rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr
      ⟨gf,rows_disjoint_union_left.mpr ⟨hf,lf'⟩⟩,single_disjoint zf⟩
  · obtain ⟨_,_,_,_,storage,_⟩ := a.closed
    obtain ⟨c,rep⟩ := a.emptyTree.1
    rw [storage] at rep
    refine Chain.cons (r:=site) (b:=∅) ?_ Chain.nil Finmap.notMem_empty child
    refine ⟨g,_,rfl,gl,d.own,h,_,rfl,hl,e.own,∅,leaf_,Finmap.empty_union.symm,
      emptySep _,⟨_,c,_,rep⟩,leaf_,∅,Finmap.union_empty.symm,rows_disjoint_comm (emptySep _),?_,rfl⟩
    change leaf.owns (optPtr (z.owner.map OwnerRec.addr)) _
    rw [owner];exact leaf_owns _ rfl
  obtain ⟨l,ll,_,_,_,kl,nl⟩ := d.line
  obtain ⟨r,rr,_,_,_,kr,nr⟩ := e.line
  obtain ⟨_,_,_,_,storage,_⟩ := a.closed
  constructor
  · simp [SiteData.ids,Finmap.keys_union,head,leaf_,single,keys_insert_eq,kl,kr,ll,rr,
      storage,owner]
    ext i;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  rw [rows_union_card child,rows_union_card gl,rows_union_card hl,kl,kr]
  simp [SiteData.ids,head,leaf_,single,keys_insert_eq,ll,rr,storage,owner,nl,nr]

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
