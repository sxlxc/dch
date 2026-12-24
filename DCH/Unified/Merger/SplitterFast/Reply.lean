module
public import DCH.Unified.Merger.SplitterFast.Closed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

/-- A pause retains the closed handle in 0. A split returns open roots and
fingers in (0,24,25) and (7,8,9), and pivot key and payload in (2,3). -/
def Reply (rel : SplitterIO.ClosedRep) (xs : Entries)
    (c : ProtectedColoring xs.length) (t : Color.State) (f : Rows) (phi : ℕ) : Prop :=
  (t.reg (Color.port 29) = .nil ∧ (∀ i, ¬ c.Uncolored i) ∧
    ∃ h, t.heap = h ∪ f ∧ h.Disjoint f ∧ rel (t.reg (Color.port 0)) xs c phi h) ∨
  (t.reg (Color.port 29) = .scalar 1 ∧
    ∃ i x l r p q, c.Uncolored i ∧ (xs.take i).getLast? = some x ∧
      (xs.drop (i-1)).head? = some x ∧ t.reg (Color.port 2) = .scalar x.1 ∧
      t.reg (Color.port 3) = x.2 ∧ t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧
      Rep (t.reg (Color.port 0)) (t.reg (Color.port 24)) (t.reg (Color.port 25)) (xs.take i) p l ∧
      Rep (t.reg (Color.port 7)) (t.reg (Color.port 8)) (t.reg (Color.port 9)) (xs.drop (i-1)) q r ∧
      phi = openPhi (xs.take i) p + openPhi (xs.drop (i-1)) q)


theorem toReply {es : Entries} {c : ProtectedColoring es.length} {t : Color.State}
    {f : Rows} {z : ℕ} (ans : Answer closed es c (base t) f z) :
    Reply closed es c t f z := by
  rcases ans with pause | ⟨i,m,hit,idx,_,out,rfl⟩
  · exact .inl pause
  obtain ⟨lo,hi⟩ := hit.real
  obtain ⟨flag,pr,l,b,q,j,eq,d,df,left,right,val⟩ := out
  refine .inr ⟨flag,i,(m.key,m.payload),l,b,q,j,hit,?_,?_,pr.1,pr.2,eq,d,df,left,right,?_⟩
  · rw [List.getLast?_eq_getElem?,List.length_take,min_eq_left hi,
      List.getElem?_take_of_lt (by omega)]
    exact idx
  · rw [List.head?_drop];exact idx
  · rw [val,Nat.mul_add,openPhi,openPhi,scale];omega
