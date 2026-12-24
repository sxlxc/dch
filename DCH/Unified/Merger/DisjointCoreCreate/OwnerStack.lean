module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteChain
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
open Archive (ChainAt Push Block firstId)
namespace Bridge

variable {f g h k : Heap} {s : Wide} {x : Data} {ss : List SiteData} {z : SiteData}
  {o : OwnerRec} {p q a u v b : Loc} {n : Option ℕ}

theorem Added.push (add : Added f k n z o u v) (owner : z.owner = some o)
    (head : SiteHead f (optPtr n)) : Push f k n z := by
  obtain ⟨g,h,d,e,gf,hgf,fr,_,_,out⟩ := add.rows
  obtain ⟨hg,hf⟩ := rows_disjoint_union_right.mp hgf
  have sp : Split (h ∪ (g ∪ f)) (g ∪ h) f :=
    ⟨by rw [← Finmap.union_assoc,rows_union_comm hg],rows_disjoint_union_left.mpr ⟨gf,hf⟩⟩
  have pre := Archive.exchange (z:=z) sp head fr
  let leaf_ := single o.addr (ownerRow o z.addr)
  change Split k leaf_ ((updField (h ∪ (g ∪ f)) n 0 (.ptr z.addr)).insert z.addr
    (siteRow z .nil (optPtr n))) at out
  rw [pre.eq,rows_union_comm (rows_disjoint_comm hg),Finmap.union_assoc] at out
  have away := rows_disjoint_union_left.mp pre.sep
  obtain ⟨all_,gl,hl⟩ := Archive.combine out (rows_disjoint_union_right.mpr ⟨hg,away.2⟩) away.1
  refine ⟨_,⟨⟨?_,?_⟩,?_⟩,(sp.fresh fr).2,all_⟩
  · obtain ⟨_,l,_,_,_,kl,_⟩ := d.line
    obtain ⟨_,r,_,_,_,kr,_⟩ := e.line
    obtain ⟨_,_,_,_,storage,_⟩ := add.closed
    simp [SiteData.ids,Finmap.keys_union,leaf_,single,keys_insert_eq,kl,kr,l,r,storage,owner]
    ext i;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  · obtain ⟨_,l,_,_,_,kl,nl⟩ := d.line
    obtain ⟨_,r,_,_,_,kr,nr⟩ := e.line
    obtain ⟨_,_,_,_,storage,_⟩ := add.closed
    rw [rows_union_card gl,rows_union_card hl,kl,kr]
    simp [SiteData.ids,leaf_,single,keys_insert_eq,l,r,storage,owner,nl,nr]
  intro prev next
  obtain ⟨_,_,_,_,storage,_⟩ := add.closed
  obtain ⟨c,rep⟩ := add.emptyTree.1
  rw [storage] at rep
  refine ⟨g,_,rfl,gl,d.own,h,_,rfl,hl,e.own,∅,leaf_,Finmap.empty_union.symm,
    emptySep _,⟨_,c,_,rep⟩,leaf_,∅,Finmap.union_empty.symm,rows_disjoint_comm (emptySep _),?_,rfl⟩
  change leaf.owns (optPtr (z.owner.map OwnerRec.addr)) _
  rw [owner];exact leaf_owns _ rfl

theorem prependOwner_runs (partner : Partner x p q a u v b) (data : Nodes s p q a b)
    (chain : ChainAt f s.heap (s.reg 22) ss)
    (U : s.reg 19 = .ptr u.addr) (V : s.reg 20 = .ptr v.addr)
    (ca : cacheLink s.heap a) (cu : cacheLink s.heap u) (cv : cacheLink s.heap v)
    (cb : cacheLink s.heap b) :
    ∃ t, ∃ z : SiteData, ∃ j, let o : OwnerRec := ⟨j,p,q,a,b⟩
      (makeOwner p.side).Runs s t 128 (s.size+6) ∧ ChainAt f t.heap (t.reg 0) (z::ss) ∧
      OwnerAt x z o ∧ Added s.heap t.heap (firstId ss) z o u v := by
  obtain ⟨t,z,j,go,cur,ok,d⟩ := makeOwner_runs partner data chain.head chain.cur U V ca cu cv cb
  exact ⟨_,_,_,go,cur.symm ▸ chain.extend (d.push ok.owner chain.head),ok,d⟩

end Bridge
end DCH.Unified.Merger.DisjointCoreCreate
