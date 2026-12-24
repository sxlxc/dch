module
public import DCH.Unified.Merger.ColumnRay.Credit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

open PerturbCmp
def splitCode : Splitter.Code := .seq 23 probe (splitAtLogRoutine.bank 4)
def splitPeak (v : Window) (f : Rows) := f.keys.card + 2*v.all.length + C_sp

structure Pair (g : Fin 32 → Word) (v : Window) (l r : Rows) (q z : ℕ) : Prop where
  left : ColumnTree (g 0) (g 29) (g 31) v.left q l
  right : ColumnTree (g 2) (g 28) (g 30) v.right z r
  leftItem : ∃ i row, g 31 = .ptr i ∧ l.lookup i = some row ∧ row payloadField = .ptr v.l.addr
  rightItem : ∃ i row, g 28 = .ptr i ∧ r.lookup i = some row ∧ row payloadField = .ptr v.r.addr

theorem payload {root : Word} {xs : List Item} {q : ℕ} {h : Rows} {a : Item}
    (m : Model root xs q h) (mem : a ∈ xs) :
    ∃ row, h.lookup a.addr = some row ∧ row payloadField = a.payload := by
  rcases m with ⟨_,rfl,_⟩ | ⟨_,_,_,t,_,e,_,_,_,ns,_⟩
  · contradiction
  obtain ⟨_,r,lk,_,_,_,_,_,_,_,pa⟩ := t.item_stored_of_mem_inOrder ns a (e.symm ▸ mem)
  exact ⟨_,lk,pa⟩

variable {τ : Params} {v : Window} {w : Loc} {s : Splitter.Mem} {o f : Rows} {phi : ℕ}

theorem splitCode_runs (input : Input s v w phi o f) (h : Brackets τ v w) :
    ∃ t l r q z k, splitCode.Runs s t k (splitPeak v f) ∧
      t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧ Pair t.reg v l r q z ∧
      k + reserve v.left.length q + reserve v.right.length z ≤
        reserve v.all.length phi + cutFee := by
  obtain ⟨u,d,p,go,hu,e,m,pos⟩ := probe_runs input h
  obtain ⟨t,l,r,q,z,k,run,ht,sep,dis,ml,mr,bill,_⟩ :=
    splitAtLogRoutine_runs (s:=u.base (R:=28) (K:=4)) (pre:=d.left) (m:=d.b) (suf:=d.suf)
      m (hu.trans input.heap) input.dis pos.root pos.pivot
  have call := splitAtLogRoutine.bank_runs (u.extra (R:=28) (K:=4)) run
  rw [Store.extend_base] at call
  have parts := e.parts
  change _ + _ ≤ _ + C_split * (1 + Nat.log 2 (min d.left.length d.right.length + 1)) at bill
  rw [parts.2.2.1,parts.2.2.2] at bill
  have le : s.size ≤ f.keys.card + 2*v.all.length := by
    have card := m.card_le
    rw [Block.all,List.length_append,parts.2.2.1,parts.2.2.2] at card
    rw [Store.size,input.heap,rows_union_card input.dis,Window.all,List.length_append];omega
  refine ⟨_,_,_,_,_,_,(Routine.seq_runs 23 go call).mono le_rfl ?_,ht,sep,dis,?_,
    amortize (v:=v) bill⟩
  · change max s.size (f.keys.card + 2*(d.left.length+d.right.length)+C_sp) ≤ _
    rw [parts.2.2.1,parts.2.2.2,splitPeak,Window.all,List.length_append]
    rw [Window.all,List.length_append] at le
    omega
  have a : u.reg 31 = endWord true d.left := by simp [pos.a,endWord,Block.left,optPtr]
  have b : u.reg 28 = endWord false d.right := pos.b
  obtain ⟨i,li,pi⟩ := payload ml (a:=d.a) (by simp [Block.left])
  obtain ⟨j,lj,pj⟩ := payload mr (a:=d.b) List.mem_cons_self
  refine ⟨?_,?_,⟨_,_,pos.a,li,pi.trans e.leftPay⟩,⟨_,_,pos.b,lj,pj.trans e.rightPay⟩⟩
  · change Rep (t.reg srcRoot) (u.reg 29) (u.reg 31) (columns v.left) q l
    rw [pos.l,a,←parts.1];exact ml.toRep
  change Rep (t.reg accRoot) (u.reg 28) (u.reg 30) (columns v.right) z r
  rw [b,pos.r,←parts.2.1];exact mr.toRep

end DCH.Unified.Merger.ColumnRay
