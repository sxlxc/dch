module
public import DCH.Unified.Merger.DisjointCoreCreate.BackSpec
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

open Bridge SymbolicCreate Archive Anchors MergerBands.Gaps
namespace Back

variable {t : Params} {I J : Inputs} {x : Data} {d hi : Bool} {s : Mem}
  {n : ℕ} {z : SymX}

theorem request (pr : Projection x I J t) (src : Sources I x) (lane_ : ∀ b, Lane x s.heap b)
    (a : Tracks t x d (s.reg 0) (s.reg 2) (z.evalX t) n)
    (ok : Located (x.lane d) (x.lane (!d)) z) (hi : Bool)
    (col : MergerInit.Retain.Col (Origins.book I x d) s.heap (s.reg 1) z) :
    ∃ out p v w k m, Request s hi z out p v w k ∧ Spec I x d hi z out p ∧
      Tracks t x d (.ptr v.addr) w (z.evalX t) m ∧ k+m = n := by
  obtain ⟨i,j,l,r,rfl⟩ := a
  have ord := sorted pr d
  rcases ok with ⟨p,q,v,b,left,right,rfl,test⟩|⟨p,v,q,prev_,next_,rfl⟩
  · have f := geometry pr left right test
    obtain ⟨k,u,go,c,eq⟩ := l.seek (lane_ d) ord left.mem.1 f.first.1.le
      (pair_stop ord left f.first.2)
    obtain ⟨m,y,run,e,sz⟩ := r.seek (lane_ (!d)) (sorted pr _) right.mem.1 f.second.1.le
      (pair_stop (sorted pr _) right f.second.2)
    exact ⟨_,_,_,_,_,u+y,.gate (link (lane_ _) left) (link (lane_ _) right) go run,
      meet_spec I hi left right test,⟨_,_,c,e,rfl⟩,by omega⟩
  have eq : (SymX.point v.point).evalX t = X t v := rfl
  obtain ⟨k,u,go,c,sz⟩ := l.seek (lane_ d) ord prev_.mem.2 eq.ge (fun _ _ h => eq.trans_lt h)
  cases hi
  · obtain ⟨m,mem,a,b,orig,y,ma,mb,wall,rd⟩ := retained (s:=s) (hi:=false) pr src prev_ col
    exact ⟨_,_,_,_,_,u+j,.origin rd (link (lane_ _) prev_) go,
      point_spec I false prev_ mem orig y ma mb wall,
      ⟨_,_,c,r,rfl⟩,by omega⟩
  obtain ⟨m,mem,a,b,orig,y,ma,mb,wall,rd⟩ := retained (s:=s) (hi:=true) pr src next_ col
  exact ⟨_,_,_,_,_,u+j,.origin rd (link (lane_ _) next_) go,
    point_spec I true next_ mem orig y ma mb wall,
    ⟨_,_,c,r,rfl⟩,by omega⟩

theorem locate (pr : Projection x I J t) (src : Sources I x) (lane_ : ∀ b, Lane x s.heap b)
    (a : Tracks t x d (s.reg 0) (s.reg 2) (z.evalX t) n)
    (ok : Located (x.lane d) (x.lane (!d)) z) (hi : Bool)
    (col : MergerInit.Retain.Col (Origins.book I x d) s.heap (s.reg 1) z) :
    ∃ u out p m, (resolve hi).Runs s u (28*(n-m)+98) s.size ∧ u.heap = s.heap ∧
      Spec I x d hi z out p ∧ Tracks t x d (u.reg 0) (u.reg 2) (z.evalX t) m ∧ m ≤ n ∧
      u.reg 1 = .ptr out.vertex.addr ∧ u.reg 3 = .ptr out.a.addr ∧ u.reg 4 = .ptr out.b.addr ∧
      u.reg 5 = .ptr p.addr ∧ u.reg 6 = .scalar out.kind.code ∧
      u.reg 10 = optPtr (out.hitA.map Loc.cache) ∧ u.reg 11 = optPtr (out.hitB.map Loc.cache) := by
  obtain ⟨out,p,v,w,k,m,q,spec,post,eq⟩ := request pr src lane_ a ok hi col
  obtain ⟨u,go,hp,l,r,h⟩ := resolve_runs col.1 q
  exact ⟨u,out,p,m,go.mono (by omega) le_rfl,hp,spec,by rw [l,r];exact post,by omega,h⟩

end Back
end DCH.Unified.Merger.DisjointCoreCreate
