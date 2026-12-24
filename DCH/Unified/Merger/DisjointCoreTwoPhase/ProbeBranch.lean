module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ProbeSite
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WalkSite
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Route
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete (rCopy rCopy_runs)
open FingerTree24SplitJoin (Rep)
open Shadow (lineWord)

def probeBranch (closed : Bool) : Machine :=
  .seq (port 27) (embed (Walk.load.toRoutine 27))
    (.seq (port 27) (probeSite closed) (rCopy (port 26) (port 0)))

structure ProbeInput (u : State) (z : SiteData) (p q l r w : Word)
    (c : ProtectedColoring z.entries.length) (f : Heap) (n : ℕ) : Prop where
  anchor_ : saved u anchor = .ptr z.addr
  flags : saved u (arg 1) = {z with closed := true}.flags
  nil : saved u (arg 9) = .nil
  tail : saved u (arg 8) = w
  rep : if z.closed then
      ∃ old, fastSplitter.closed z.handle z.entries old z.splitterPhi z.storage ∧ old.Shrinks c
    else ∃ k, Rep z.handle p q z.entries k z.storage ∧
      z.splitterPhi = fastSplitter.openPhi z.entries k
  sp : Split u.heap z.storage f
  rows : Archive.Detached f z
  head : f.lookup z.addr = some (siteRow z p q l r)
  oracle : SplitterIO.Oracle shadowOracle coreOracleCost f (lineWord (facingLine z.lo))
    (lineWord (facingLine z.hi)) z.entries c
  divide : CanDivide u z c f l r n

variable {u t : State} {z : SiteData} {p q l r w : Word}
    {c : ProtectedColoring z.entries.length} {f : Heap} {n : ℕ}

theorem Answer.bill {k : ℕ} {sites : List SiteData} (ans : Answer u t z c f l r n k sites) (tail : saved u (arg 8) = w) :
    ((sites.length = 1 ∧ (low t).reg 26 = w) ∨
      ∃ x y, sites = [x,y] ∧ (low t).reg 26 = .ptr x.addr ∧
        field t.heap x.addr 9 = .ptr y.addr ∧ field t.heap y.addr 9 = w ∧
        sliceLen t.heap (true,x) + sliceLen t.heap (false,y) = n) ∧
      k + archiveReserve sites ≤ siteReserve z + probeFee + 119 := by
  rcases ans with ⟨_,root,q,h,rfl,_,_,_,head,pay⟩|
    ⟨v,_,_,_,_,_,_,x,y,rfl,_,_,_,bank,_,_,_,_,_,children,len,pay⟩
  · refine ⟨.inl ⟨rfl,head.trans tail⟩,?_⟩
    simp only [archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
  exact ⟨.inr ⟨x,y,rfl,children.head,children.link,by rw [children.tail,bank,tail],len⟩,pay⟩

theorem probeBranch_runs (pos : (low u).reg 0 = .ptr z.addr)
    (data : ProbeInput u z p q l r w c f n) :
    ∃ t v k, ∃ sites : List SiteData, (probeBranch z.closed).Runs u t (k+10)
      (u.size+6+fastSplitter.C*(1+z.entries.length)) ∧
      saved t = pushed u z sites ∧ t.heap = v.heap ∧ Answer u v z c f l r n k sites ∧
      ((sites.length = 1 ∧ (low t).reg 0 = w) ∨
       ∃ x y, sites = [x,y] ∧ (low t).reg 0 = .ptr x.addr ∧ field t.heap x.addr 9 = .ptr y.addr ∧
         field t.heap y.addr 9 = w ∧ sliceLen t.heap (true,x) + sliceLen t.heap (false,y) = n) ∧
      k + archiveReserve sites ≤ siteReserve z + probeFee + 119 := by
  obtain ⟨j,one,bank,h,root,a,b,_⟩ := Walk.load_runs pos ((swapSplit data.sp).read data.head)
  have tree : atTree j z c := by
    unfold atTree
    have zroot : j.reg (port 0) = z.handle := root
    rw [zroot]
    rw [root,a,b]
    exact data.rep
  obtain ⟨v,k,sites,two,keep,ans⟩ := probeSite_runs (s:=j) (by rw [bank,data.anchor_])
    (by rw [bank,data.flags]) (by rw [bank,data.nil]) tree (h.symm ▸ data.sp)
    data.rows data.head data.oracle (n:=n) (by
      intro i x hit key
      obtain ⟨xs,ys,ok,len⟩ := data.divide i x hit key
      exact ⟨xs,ys,ok.bank bank,len⟩)
  have bill := ans.bill (w:=w) (by rw [bank,data.tail])
  obtain ⟨shape,cost⟩ := bill
  let t := v.put (port 0) (v.reg (port 26))
  have go := rCopy_runs v (port 26) (port 0)
  have save : saved t = saved v := by funext i;exact Function.update_of_ne (apart i 0) ..
  refine ⟨t,v,k,sites,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two go)).mono
    (by omega) (by have := one.output_size;have := two.output_size;omega),by rw [save,keep,pushed,pushed,bank],
    rfl,?_,shape,cost⟩
  unfold Answer at ans ⊢
  rw [bank] at ans
  exact ans

end DCH.Unified.Merger.DisjointCoreTwoPhase
