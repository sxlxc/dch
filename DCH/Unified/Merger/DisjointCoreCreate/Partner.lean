module
public import DCH.Unified.Merger.DisjointCoreCreate.Projection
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

open Filter
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Name)
namespace Bridge

/-- The candidate is described entirely by lane links and symbolic tests. -/
structure Partner (x : Data) (p q a u v b : Loc) : Prop where
  mixed : (p,q) ∈ DisjointCoreCreate.mixed x.hull
  left : Consecutive (x.lane p.side) a u
  right : Consecutive (x.lane q.side) v b
  low : before p.point a.point = true
  high : before b.point q.point = true
  rise : MergerInit.rises (a.point,u.point) (v.point,b.point) = true

variable {x : Data} {p q a u v b : Loc} {I J : Inputs} {t : Params}

theorem Projection.partner (z : Projection x I J t) (link : (p,q) ∈ mixed x.hull) :
    ∃ a u v b, Partner x p q a u v b := by
  obtain ⟨i,j,⟨k,l,e,ik,lj,xa,xb,ya,yb,ord,_⟩,lo,hi⟩ := z.proper link
  obtain ⟨a,u,left,rfl,rfl⟩ := from_adjacent (z.chain _) ik
  obtain ⟨v,b,right,rfl,rfl⟩ := from_adjacent (z.chain _) lj
  obtain ⟨hp,hq,_⟩ := mixed_mem link
  have A := inAll left.mem.1
  have B := inAll right.mem.2
  refine ⟨a,u,v,b,link,left,right,(z.le (z.links hp) A).mpr lo,
    (z.le B (z.links hq)).mpr hi,?_⟩
  exact (MergerInit.rises_iff z.test
    (a:=(a.point,u.point)) (b:=(v.point,b.point))
    ⟨z.pool _ A,z.pool _ (inAll left.mem.2)⟩
    ⟨z.pool _ (inAll right.mem.1),z.pool _ B⟩).mpr (rising ik lj xa xb ya yb ord)

theorem partners {d : Directory} {s : Store R_core 10} {f h : Heap} {n : Name}
    (m : Merged d I f s x n h) (link : (p,q) ∈ mixed x.hull) :
    ∃ a u v b, Partner x p q a u v b := by
  obtain ⟨_,z⟩ := (projection m).exists
  exact z.partner link

theorem Partner.spec (h : Partner x p q a u v b) (z : Projection x I J t) :
    let S := (J.side p.side).toFinset
    let T := (J.side q.side).toFinset
    BridgeEvent S T (p.eval t) (q.eval t) (a.eval t) (b.eval t) ∧
      ∃ (i : EdgeEquality S T ∅) (j : EdgeEquality T S ∅),
        i.point = j.point ∧ i.l = a.eval t ∧ i.r = u.eval t ∧ j.l = v.eval t ∧ j.r = b.eval t ∧
        (p.eval t).1 < i.point.1 ∧ i.point.1 < (q.eval t).1 := by
  have left := h.left.eval (z.chain _)
  have right := h.right.eval (z.chain _)
  obtain ⟨hp,hq,_⟩ := mixed_mem h.mixed
  have A := inAll h.left.mem.1
  have B := inAll h.right.mem.2
  have lo := (z.le (z.links hp) A).mp h.low
  have hi := (z.le B (z.links hq)).mp h.high
  have rise := (MergerInit.rises_iff z.test
    (a:=(a.point,u.point)) (b:=(v.point,b.point))
    ⟨z.pool _ A,z.pool _ (inAll h.left.mem.2)⟩
    ⟨z.pool _ (inAll h.right.mem.1),z.pool _ B⟩).mp h.rise
  obtain ⟨e,xa,xb,ya,yb,ord⟩ := meeting left right rise
  obtain ⟨i,j,ei,ej,ia,iu,jv,jb⟩ := equalities left right xa xb ya yb
  have L := lo.trans_lt xa.1
  have R' := xb.2.trans_le hi
  exact ⟨.transverse _ _ e left right xa xb ya yb ord ⟨L,R'⟩,
    i,j,ei.trans ej.symm,ia,iu,jv,jb,by rw [ei];exact L,by rw [ei];exact R'⟩

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
