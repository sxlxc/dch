module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardSingle
import Mathlib.Tactic

/-! Reinterpreting a physical joined tree preserves all admissible guard colorings. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace GuardLift
open PointerMachine HeapFrame DCH.Merger
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open SplitterFast
open scoped Classical
open CertRefine.Seed (Contains)
variable {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es fs : Entries} {c : ProtectedColoring es.length} {w : Word} {v u : Regs}
set_option maxRecDepth 4096
set_option maxHeartbeats 600000


variable {d : ProtectedColoring fs.length} {k : Rows}

theorem segments (layout : Layout v xs ys zs p q a b g) (inc : Contains g h) :
    Chain h xs ∧ Chain h ys ∧ Chain h zs := by
  obtain ⟨both,inside⟩ := packet_chain layout.pkt inc
  have l : Contains a h := fun _ _ rd => both _ _ (TieBookWrapper.leftRead rd)
  have r : Contains b h := by
    intro i row rd
    have off := fun m => layout.dis i m (Finmap.mem_of_lookup_eq_some rd)
    exact both _ _ (by rwa [Finmap.lookup_union_right off])
  exact ⟨(shape_chain layout.root l).1,inside,(shape_chain layout.side.shape r).1⟩

theorem joined (one : JoinedRep v es c p a) (two : JoinedRep u fs d q b)
    (same : snap v true = snap u true) (inc : Contains a h) (sub : Contains b h) :
    es = fs ∧ JoinedRep u es c q b := by
  obtain ⟨x,y,z,_,_,_,_,m,vals,ord,valid,_⟩ := one
  obtain ⟨l,t,r,p',q',a',b',n,vals',_,_,fee⟩ := two
  obtain ⟨left,mid,right⟩ := segments m inc
  obtain ⟨first,cur,last⟩ := segments n sub
  have le : x = l := left.same first
    (m.left.symm.trans ((show v 24 = u 24 from congrFun same 1).trans n.left))
  have mi : y = t := mid.same cur
    (m.cur.symm.trans ((show v 11 = u 11 from congrFun same 8).trans n.cur))
  have re : z = r := right.same last
    (m.side.left.symm.trans ((show v 8 = u 8 from congrFun same 5).trans n.side.left))
  subst l t r
  exact ⟨vals.symm.trans vals',x,y,z,p',q',a',b',n,vals,ord,valid,fee⟩

theorem compare (one : fastSplitter.closed w es c p g) (two : fastSplitter.closed w fs d q k)
    (inc : Contains g h) (sub : Contains k h) :
    es = fs ∧ fastSplitter.closed w es c q k := by
  change closed w es c p g at one
  change closed w fs d q k at two
  change es = fs ∧ closed w es c q k
  rcases one with ⟨rfl,rfl,_⟩ | ⟨ne,i,v,a,hdr,rep⟩
  · rcases two with ⟨_,rfl,rfl,rfl⟩ | ⟨_,_,_,_,⟨_,eq,_⟩,_⟩
    · exact ⟨rfl,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    contradiction
  rcases two with ⟨nil,_⟩ | ⟨_,j,u,b,other,ok⟩
  · obtain ⟨_,eq,_⟩ := hdr
    cases nil.symm.trans eq
  obtain ⟨rfl,same,ca,cb⟩ := compare_header hdr other inc sub
  cases i
  · obtain ⟨eq,live⟩ := single rep ok same ca cb
    exact ⟨eq,.inr ⟨ne,false,u,b,other,live⟩⟩
  obtain ⟨eq,live⟩ := joined rep ok same ca cb
  exact ⟨eq,.inr ⟨ne,true,u,b,other,live⟩⟩

end GuardLift
end DCH.Unified.Merger.PhysMergerFinal.Finish
