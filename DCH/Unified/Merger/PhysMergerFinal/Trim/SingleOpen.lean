module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.SingleCut
import Mathlib.Tactic

/-! The split at the guard releases enough potential to pay for the previous
fingers' moves as well as the split itself. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep)
open SplitterFast
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f : Rows}
  {es : Entries} {c : ProtectedColoring es.length}
open DisjointCoreTwoPhase (traversal)

open FingerTree24SplitJoin (C_split)

def guardFee := SplitterFast.splitAllowance + C_open + 121

theorem single_debit {m w r : ℕ} (near : m ≤ 2*(min ys.length zs.length).log2+8)
    (cost : w + scale*(q+r) ≤ scale*p + C_split*(1+Nat.log 2 (min ys.length zs.length+1))+121)
    (len : es.length = ys.length + zs.length) :
    w + (walkReserve (values ys) q + walkReserve (values zs) r) ≤
      total es (closedSinglePhi es.length p m) + rate_sp * guardFee := by
  have credit := split_credit ys.length zs.length m near
  have del := sizeCredit_delete (ys.length+1)
  rw [Nat.add_sub_cancel] at del
  have paid : w + (openPhi (values ys) q + openPhi (values zs) r) ≤
      closedSinglePhi es.length p m + guardFee := by
    simp only [openPhi,closedSinglePhi,values,List.length_map,len,guardFee]
    rw [Nat.mul_add] at cost
    omega
  have pay := Full.weighted (c:=coreOracleCost) paid
  change w + rate_sp * (openPhi (values ys) q + openPhi (values zs) r) ≤
    rate_sp * (closedSinglePhi es.length p m + guardFee) at pay
  rw [Nat.mul_add,Nat.mul_add] at pay
  simp only [total,walkReserve,fastSplitter.openPhi_spec,values,List.length_map,len,Nat.mul_add] at pay ⊢
  omega

def singlePrepare (back : Bool) : ClosedTree.Program := seq (liftCode unpack) (separate back)

theorem singlePrepare_runs {h : Rows} {phi : ℕ}
    (tree : Wrapped false Single (s.reg 0) es c phi h) (sp : Split s.heap h f)
    (back : Bool) :
    ∃ t far credit w, Run (singlePrepare back) s t w (s.size+2*es.length+1) ∧
      Two t back (traversal back es) far credit f ∧ Guards back c far ∧
      (es.map Prod.fst).Pairwise (· < ·) ∧
      w + credit ≤ total es phi + rate_sp * guardFee + 28 := by
  obtain ⟨v,d,header,rep⟩ := tree
  obtain ⟨u,start,hp,dis,k⟩ := unpack_runs header sp.eq sp.sep
  obtain ⟨xs,p,m,eq,ready,⟨l,r,act⟩,rfl⟩ := rep.ready k hp dis
  have len := size_eq eq
  obtain ⟨t,w,ys,zs,q,z,g,b,go,pair,shape,guards,near,cost⟩ := separate_runs back ready act
  have count := shape_size back shape
  have pay := single_debit near cost (len.symm.trans count)
  have cap : s.size = d.keys.card+1+f.keys.card := by
    rw [Store.size,sp.eq,rows_union_card sp.sep,header.card]
  refine ⟨t,zs.length,walkReserve (values ys) q + walkReserve (values zs) z,_,((lifted start).seq go).mono le_rfl (by omega),
    ?_,?_,?_,?_⟩
  · have tr : traversal back es =
        traversal back (values ys) ++ traversal back (values zs) := by
      cases back <;> simp [SplitShape] at shape <;> simp [←eq,shape,values,traversal]
    rw [tr];exact two_of_pair pair back
  · have cast {n m : ℕ} (e : m = n) (col : ProtectedColoring n)
        (yes : Guards back (reindex col e) zs.length) : Guards back col zs.length := by
      subst m;exact yes
    exact cast len c guards
  · rw [←eq]
    simpa [values,Function.comp_def] using ready.sorted
  rw [len]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
