module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeSingle
import Mathlib.Tactic

/-! Only a suspended single tree can survive normalization at an extreme search guard. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open FingerTree24SplitJoin (Rep)
open SplitterFast DisjointCoreCreate
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical
open DisjointCoreTwoPhase (traversal)

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es : Entries} {c : ProtectedColoring es.length} {w : Word} {v : Regs}
  {back : Bool} {far credit : ℕ}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def Endpoint {n : ℕ} (c : ProtectedColoring n) :=
  c.beforeBlue.val = 0 ∨ c.redEnd.val = n

def Result (w : Word) (es : Entries) (c : ProtectedColoring es.length) (p : ℕ) (h : Heap) :=
  fastSplitter.closed w es c p h ∧
    (Endpoint c → es ≠ [] → Wrapped false Single w es c p h)

theorem Fresh.result (one : Fresh w es p h) (c : ProtectedColoring es.length) :
    Result w es c p h := by
  obtain ⟨v,a,hdr,xs,k,m,eq,shape,l,r,⟨i,j,act⟩,bill⟩ := one.2
  have packed : Wrapped false Single w es c p h := by
    have shrink : (SplitterIO.allBoth es).Shrinks c := ⟨Nat.le_of_lt_succ c.redEnd.isLt,Nat.zero_le _⟩
    exact ⟨_,_,hdr,_,_,_,eq,shape,l,r,⟨i,j,act.shrink shrink⟩,bill⟩
  have ne : es ≠ [] := by
    intro e
    obtain ⟨_,addr,_⟩ := hdr
    have empty : closed w [] (SplitterIO.allBoth []) p h := e ▸ one.1.closed
    have nil := (closed_empty empty).1
    rw [nil] at addr;contradiction
  exact ⟨.inr ⟨ne,false,packed⟩,fun _ _ => packed⟩

theorem nonempty_tree (tree : OpenShape w xs p a) (nz : w ≠ .nil) : 0 < xs.length := by
  cases tree with
  | empty => contradiction
  | live tr => exact List.length_pos_iff.mpr tr.nonempty

theorem middle_end (rep : JoinedRep v es c p h) (lo : v 0 ≠ .nil)
    (hi : v 7 ≠ .nil) : ¬ Endpoint c := by
  obtain ⟨xs,ys,zs,k,j,a,b,l,eq,_,val,_⟩ := rep
  have len := size_eq eq
  rw [List.length_append,List.length_append] at len
  have lower := val.bracket.lower
  have upper := val.bracket.upper
  have pre := nonempty_tree l.root lo
  have post := nonempty_tree l.side.shape hi
  unfold Endpoint
  omega

def Firm (w : Word) (h : Heap) :=
  ∀ i r, w = .ptr i → h.lookup i = some r → r 9 = .scalar 2 → r 0 ≠ .nil ∧ r 4 ≠ .nil

theorem firm_single (rep : Wrapped false Single w es c p h) : Firm w h := by
  obtain ⟨v,_,⟨j,rfl,_,rfl⟩,_⟩ := rep
  intro i r eq lk tag
  cases eq
  rw [Finmap.lookup_insert] at lk
  obtain rfl := Option.some.inj lk
  change Word.scalar 1 = .scalar 2 at tag
  norm_num at tag

theorem Firm.result (firm : Firm w h) (tree : fastSplitter.closed w es c p h) :
    Result w es c p h := by
  refine ⟨tree,?_⟩
  intro extreme ne
  rcases tree with ⟨_,eq,_⟩|⟨_,j,rep⟩
  · exact (ne eq).elim
  cases j
  · exact rep
  obtain ⟨v,_,⟨i,ptr,_,rfl⟩,rep⟩ := rep
  obtain ⟨lo,hi⟩ := firm i _ ptr (Finmap.lookup_insert _) rfl
  exact (middle_end rep lo hi extreme).elim

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
