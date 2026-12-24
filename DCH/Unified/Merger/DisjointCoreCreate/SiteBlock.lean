module
public import DCH.Unified.Merger.DisjointCoreCreate.MakeSite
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
namespace Archive

def childrenOfSite : Fields 32 :=
  .child 2 bounds (.child 3 bounds (.child 4 tree.lift (.child 5 leaf.lift .empty)))

structure Block (z : SiteData) (g : Heap) : Prop where
  inv : Inventory g z.ids.tail
  own : ∀ p q, childrenOfSite.owns (siteRow z p q) g

structure Push (f h : Heap) (n : Option ℕ) (z : SiteData) : Prop where
  parts : ∃ g, Block z g ∧ z.addr ∉ f ∧
    Split h g ((updField f n 0 (.ptr z.addr)).insert z.addr (siteRow z .nil (optPtr n)))

variable {f g h k : Heap} {z : SiteData} {a b : EndSpec} {r : ℝ}
  {n : Option ℕ} {i : ℕ} {w : Word}

theorem combine {t : Heap} (p : Split t k (h ∪ (g ∪ f))) (d : h.Disjoint (g ∪ f))
    (e : g.Disjoint f) : Split t (g ∪ (h ∪ k)) f ∧ g.Disjoint (h ∪ k) ∧ h.Disjoint k := by
  obtain ⟨x,y,j⟩ := p.rotate d e
  obtain ⟨kh,kf⟩ := rows_disjoint_union_right.mp y
  have hf := (rows_disjoint_union_right.mp d).2
  have dis := rows_disjoint_union_right.mp x.sep
  have gk := dis.1
  have gh := (rows_disjoint_union_right.mp dis.2).1
  exact ⟨⟨by rw [x.eq,← Finmap.union_assoc (s₁:=k),rows_union_comm kh,← Finmap.union_assoc],
    rows_disjoint_union_left.mpr ⟨e,rows_disjoint_union_left.mpr ⟨hf,kf⟩⟩⟩,
    rows_disjoint_union_right.mpr ⟨gh,gk⟩,rows_disjoint_comm kh⟩

theorem Layers.block (layers : Layers f h a b z.lo z.hi z.inner r z.handle z.splitterPhi z.storage)
    (keys : z.keys = z.inner.map (Payload.key r)) (nil : z.owner = none) :
    ∃ g, Split h g f ∧ Block z g := by
  obtain ⟨i,j,sp,hg,gf,l,u⟩ := layers.split
  obtain ⟨total,sep,dis⟩ := combine sp hg gf
  have cl := layers.tree.stored.closed
  have ent : z.entries = z.inner.map (Payload.entry r) := by
    rw [SiteData.entries,keys,Payload.entries]
  rw [← ent] at cl
  refine ⟨_,total,⟨?_,?_⟩,?_⟩
  · obtain ⟨_,_,lo,lk,_⟩ := l.rows
    obtain ⟨_,_,hi,rk,_⟩ := u.rows
    simp [SiteData.ids,lo,hi,EndSpec.data,Finmap.keys_union,lk,rk,nil]
    ext i;simp only [Finset.mem_insert];tauto
  · obtain ⟨_,_,lo,lk,ne,_⟩ := l.rows
    obtain ⟨_,_,hi,rk,nq,_⟩ := u.rows
    rw [rows_union_card sep,rows_union_card dis,lk,rk]
    simp [SiteData.ids,lo,hi,EndSpec.data,nil,ne,nq];omega
  intro p q
  refine ⟨i,_,rfl,sep,l.own,j,_,rfl,dis,u.own,z.storage,∅,Finmap.union_empty.symm,
    rows_disjoint_comm (emptySep _),⟨_,_,_,cl⟩,∅,∅,Finmap.empty_union.symm,emptySep _,?_,rfl⟩
  change leaf.owns (optPtr (z.owner.map OwnerRec.addr)) ∅
  rw [nil];exact Chain.nil

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
