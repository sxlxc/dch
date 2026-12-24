module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.JoinedOpen
import Mathlib.Tactic

/-! Split a paused single at a retained guard. A missing guard is a
sentinel and only requires moving a constant number of registers. This
cut uses no duplicate item. -/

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

variable {i m l r : ℕ}

def guardPort (back : Bool) : Fin 32 := if back then 10 else 9

def seedGuard (back : Bool) : Micro :=
  .seq (.copy (guardPort back) 21) pivotStep

def realGuard (back : Bool) : ClosedTree.Program :=
  seq (liftCode ((seedGuard back).toRoutine 27)) cutCode

theorem realGuard_runs (back : Bool) (src : SplitterFast.Ready s xs p a f)
    (pt : s.reg (guardPort back) = ptr xs i) (lo : 0 < i) (hi : i ≤ xs.length) :
    ∃ t w ys zs q r g b, Run (realGuard back) s t w (f.keys.card+2*xs.length+2) ∧
      Pair t ys zs q r g b f ∧ xs = ys ++ zs ∧ ys.length = i-1 ∧
      w + scale*(q+r) ≤ scale*p + C_split*(1+Nat.log 2 (min ys.length zs.length+1))+80 := by
  have lt : i-1 < xs.length := by omega
  let k := xs[i-1]
  have addr : s.reg (guardPort back) = .ptr k.addr := pt.trans (ptr_item lo hi)
  obtain ⟨row,lk,key,pay⟩ := src.lookup (List.getElem_mem lt)
  let u := ((((s.put 21 (.ptr k.addr)).put 1 (.ptr k.addr)).put 2 (.scalar k.key)).put 3 k.payload).put 29 (.scalar 1)
  have read : ((seedGuard back).toRoutine 27).Runs s u 9 s.size := by
    refine (Step.sound _ _ ?_).1
    change s.heap.lookup k.addr = _ at lk
    simp +decide [seedGuard,pivotStep,Step.seqList,Step.exec,addr,lk,key,pay,u,Store.put,k]
  have live : SplitterFast.Ready u xs p a f := by
    refine ⟨?_,src.heap,src.disj,?_,?_,?_,?_⟩ <;>
      simp +decide [u,Store.put,src.shape,src.left,src.right,src.null,src.unit]
  let pre := xs.take (i-1)
  let post := xs.drop i
  have tail : xs.drop (i-1) = k::post := by rw [List.drop_eq_getElem_cons lt,Nat.sub_add_cancel lo]
  have eq : xs = pre ++ k::post := by rw [←tail,List.take_append_drop]
  have len : pre.length = i-1 := by simp [pre,min_eq_left lt.le]
  obtain ⟨t,w,g,b,q,r,call,pair,_,_,bill⟩ := SplitterFast.cut_runs (pre:=pre) (m:=k) (suf:=post)
    (show SplitterFast.Ready u (pre ++ k::post) p a f by rw [←eq];exact live)
    (by simp +decide [Splitter.Full.pivot,u,Store.put]) (by simp +decide [u,Store.put])
    (by simp [u,Store.put])
  have sz := src.size_le
  have size := congrArg List.length eq
  rw [List.length_append] at size
  exact ⟨t,_,_,_,q,r,g,b,((lifted read).seq call).mono le_rfl (by omega),pair,eq,len,by omega⟩

def noGuard : Micro := .seqList [.copy 0 7,.copy 24 8,.copy 25 9,.clear 0,.clear 24,.clear 25]

theorem noGuard_runs (src : SplitterFast.Ready s xs p a f) :
    ∃ t, (noGuard.toRoutine 27).Runs s t 11 s.size ∧ Pair t [] xs 0 p ∅ a f := by
  let t := (((((s.put 7 (s.reg 0)).put 8 (s.reg 24)).put 9 (s.reg 25)).put 0 .nil).put 24 .nil).put 25 .nil
  have run : (noGuard.toRoutine 27).Runs s t 11 s.size := (Step.sound _ _ rfl).1
  refine ⟨_,run,⟨?_,?_,fun _ h => (Finmap.notMem_empty h).elim,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,src.disj⟩
  all_goals simp +decide [t,Store.put,src.shape,src.heap,src.left,src.right,src.null,src.unit,
    firstPtr,lastPtr,Splitter.OpenShape.empty]

def oriented (back : Bool) : ClosedTree.Program :=
  if back then seq (realGuard true) flipCode else realGuard false

def separate (back : Bool) : ClosedTree.Program :=
  branch (guardPort back) 27 (liftCode (noGuard.toRoutine 27)) (oriented back)

def SplitShape (back : Bool) (xs ys zs : List Item) :=
  xs = if back then zs ++ ys else ys ++ zs

theorem oriented_runs (back : Bool) (src : SplitterFast.Ready s xs p a f)
    (pt : s.reg (guardPort back) = ptr xs i) (lo : 0 < i) (hi : i ≤ xs.length) :
    ∃ t w ys zs q r g b, Run (oriented back) s t w (f.keys.card+2*xs.length+2) ∧
      Pair t ys zs q r g b f ∧ SplitShape back xs ys zs ∧
      (if back then zs.length = i-1 else ys.length = i-1) ∧
      w + scale*(q+r) ≤ scale*p + C_split*(1+Nat.log 2 (min ys.length zs.length+1))+120 := by
  obtain ⟨u,w,ys,zs,q,r,g,b,go,pair,eq,len,fee⟩ := realGuard_runs back src pt lo hi
  cases back
  · exact ⟨u,_,_,_,_,_,_,_,go,pair,eq,len,by omega⟩
  obtain ⟨t,rev,post⟩ := flip_runs u
  have size := Full.Run.output go
  exact ⟨t,_,_,_,_,_,_,_,(go.seq (lifted rev)).mono le_rfl (by omega),pair.flip post,
    eq,len,by rw [Nat.add_comm r q,min_comm];omega⟩



theorem shape_size (back : Bool) (eq : SplitShape back xs ys zs) :
    xs.length = ys.length + zs.length := by
  cases back <;> simp [SplitShape] at eq <;> simp [eq,Nat.add_comm]

theorem separate_runs {c : ProtectedColoring xs.length}
    (back : Bool) (src : SplitterFast.Ready s xs p a f)
    (active : SplitterFast.Active xs a s.reg c m l r) :
    ∃ t w ys zs q z g b, Run (separate back) s t w (f.keys.card+2*xs.length+2) ∧
      Pair t ys zs q z g b f ∧ SplitShape back xs ys zs ∧ Guards back c zs.length ∧
      m ≤ 2*(min ys.length zs.length).log2+8 ∧
      w + scale*(q+z) ≤ scale*p + C_split*(1+Nat.log 2 (min ys.length zs.length+1))+121 := by
  have hl := active.guard.ordered
  have hr := active.guard.bound
  have lo := active.guard.red
  have hi := active.guard.blue
  let i := if back then r else l
  have pt : s.reg (guardPort back) = ptr xs i := by
    cases back
    · exact active.left
    exact active.right
  have near : Near xs.length m i := by
    cases back
    · exact active.bound.2.1
    exact active.bound.2.2
  have size := src.size_le
  by_cases real : 0 < i ∧ i ≤ xs.length
  · have ne : s.reg (guardPort back) ≠ s.reg 27 := by
      rw [pt,ptr_item real.1 real.2,src.null];simp
    obtain ⟨t,w,ys,zs,q,z,g,b,go,pair,shape,pos,bill⟩ :=
      oriented_runs back src pt real.1 real.2
    have n := shape_size back shape
    refine ⟨t,_,_,_,_,_,_,_,(Run.no ne go).mono le_rfl (by omega),pair,shape,?_,?_,by omega⟩
    · cases back <;> simp only [i,Guards,Bool.false_eq_true,↓reduceIte] at pos ⊢ <;> omega
    unfold Near at near
    cases back
    · change ys.length = i-1 at pos
      rw [pos,show zs.length = xs.length - (i-1) by omega]
      exact near
    change zs.length = i-1 at pos
    rw [min_comm,pos,show ys.length = xs.length - (i-1) by omega]
    exact near
  have endpoint : i = 0 ∨ i = xs.length+1 := by
    have cap : i ≤ xs.length+1 := by unfold i;split <;> omega
    omega
  have nil : s.reg (guardPort back) = s.reg 27 := by
    rw [pt,src.null]
    rcases endpoint with e|e
    · rw [e,ptr_zero]
    rw [e,ptr_past]
  obtain ⟨t,go,pair⟩ := noGuard_runs src
  refine ⟨t,_,_,_,_,_,_,_,(Run.yes nil (lifted go)).mono le_rfl (by omega),pair,?_,?_,?_,
    by rw [Nat.zero_add];omega⟩
  · cases back <;> simp [SplitShape]
  · cases back
    · simp [Guards]
    exact Nat.le_of_lt_succ c.redEnd.isLt
  rcases endpoint with e|e <;> simpa [Near,e] using near

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
