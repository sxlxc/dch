module
public import DCH.Unified.Merger.SplitterFast.Answer
public import DCH.Unified.Merger.SplitterFast.Finish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (Side pivot protect overlay protect_runs Flipped flipHeap flip_runs flipStep preserve
  insertFee weighted scaled Output cutPorts cutEnd shape)

open Splitter.Full (below peel)
def joinedPhi (p q x y z : ℕ) := savedBlocks p q y + sizeCredit x + sizeCredit z + C_open*y

structure Layout (v : Regs) (xs ys zs : List Item) (p q : ℕ) (a b h : Rows) : Prop where
  root : OpenShape (v 0) xs p a
  left : v 24 = firstPtr xs
  right : v 25 = lastPtr xs
  side : Side v zs q b
  cur : v 11 = firstPtr ys
  dis : a.Disjoint b
  pkt : Packet (a ∪ b) ys h

def JoinedRep (v : Regs) (es : Entries) (c : ProtectedColoring es.length) (phi : ℕ) (d : Rows) :=
  ∃ xs ys zs p q a b, Layout v xs ys zs p q a b d ∧
    values (xs ++ ys ++ zs) = es ∧ (es.map Prod.fst).Pairwise (· < ·) ∧
    SplitterJoin.Valid c xs.length (xs.length+ys.length) ∧ phi = joinedPhi p q xs.length ys.length zs.length

variable {s : Mem} {xs ys zs : List Item} {p q phi : ℕ} {a g b f h d : Rows}
  {es : Entries} {c : ProtectedColoring es.length} {w : Word}

theorem JoinedRep.space {v : Regs} (u : JoinedRep v es c phi d) :
    d.keys.card ≤ 2*es.length := by
  obtain ⟨xs,ys,zs,_,_,_,_,l,eq,_⟩ := u
  have card {r x z k} (o : OpenShape r x z k) : k.keys.card ≤ 2*x.length := by
    cases o with
    | empty => simp
    | live m => exact m.card_le
  have := card l.root
  have := card l.side.shape
  have len := size_eq eq
  rw [List.length_append,List.length_append] at len
  rw [l.pkt.card,rows_union_card l.dis];omega


def saveJoined := Routine.seq 27 (Assignment.routine (.copy 31 11) 10) (pack true)

theorem saveJoined_runs (u : Blocks s xs ys zs p q a g b f)
    (eq : values (xs ++ ys ++ zs) = es) (ord : (es.map Prod.fst).Pairwise (· < ·))
    (valid : SplitterJoin.Valid c xs.length (xs.length+ys.length)) :
    ∃ t d, saveJoined.Runs s t 29 (s.size+1) ∧ t.heap = d ∪ f ∧ d.Disjoint f ∧
      t.reg 29 = .nil ∧ Wrapped true JoinedRep (t.reg 0) es c
        (joinedPhi p q xs.length ys.length zs.length) d := by
  obtain ⟨pkt,dis⟩ := u.whole
  obtain ⟨ab,af⟩ := (Finmap.disjoint_union_right ..).mp dis
  have df := (Finmap.disjoint_union_left ..).mpr ⟨af,u.dis⟩
  rw [←Finmap.union_assoc,Finmap.union_comm_of_disjoint df] at pkt
  obtain ⟨h,pk,fd,heap⟩ := peel pkt (Finmap.Disjoint.symm _ _ df)
  rw [Finmap.union_comm_of_disjoint fd] at heap
  let v := s.put 11 (s.reg 31)
  have cp : (Assignment.routine (.copy 31 11) 10).Runs s v 1 s.size := Assignment.runs rfl
  have layout : Layout v.reg xs ys zs p q a b h := by
    refine ⟨?_,?_,?_,⟨?_,?_,?_⟩,?_,ab,pk⟩
    all_goals simp +decide [v,Store.put,u.left.shape,u.left.left,u.left.right,
      u.side.shape,u.side.left,u.side.right,u.cursor]
  obtain ⟨t,d,run,out,disj,fl,hdr⟩ := pack_runs (s:=v) true heap (Finmap.Disjoint.symm _ _ fd)
  exact ⟨t,d,(Routine.seq_runs 27 cp run).mono le_rfl (by change max s.size (s.size+1) ≤ _;omega),
    out,disj,fl,_,_,hdr,_,_,_,_,_,_,_,layout,eq,ord,valid,rfl⟩

def resetCursors : Micro := .seq (.copy 11 31) (.copy 8 30)
theorem reset_runs {v : Regs} {u : Mem} (k : Restored u s v true)
    (rep : JoinedRep v es c phi d) (heap : s.heap = d ∪ f) (dh : d.Disjoint f) :
    ∃ t xs ys zs p q a g b, (resetCursors.toRoutine 27).Runs s t 3 s.size ∧
      Blocks t xs ys zs p q a g b f ∧ t.reg 4 = s.reg 4 ∧ t.reg 5 = s.reg 5 ∧
      values (xs ++ ys ++ zs) = es ∧ (es.map Prod.fst).Pairwise (· < ·) ∧
      SplitterJoin.Valid c xs.length (xs.length+ys.length) ∧
      phi = joinedPhi p q xs.length ys.length zs.length ∧ d.keys.card = a.keys.card+b.keys.card+ys.length := by
  obtain ⟨xs,ys,zs,p,q,a,b,l,eq,ord,valid,val⟩ := rep
  let t := (s.put 31 (s.reg 11)).put 30 (s.reg 8)
  have last : (resetCursors.toRoutine 27).Runs s t 3 s.size :=
    (Step.sound _ _ (by simp +decide [resetCursors,Step.exec,t,Store.put])).1
  have df : (a ∪ b).Disjoint f := fun i m => dh i (below l.pkt m)
  obtain ⟨af,bf⟩ := (Finmap.disjoint_union_left ..).mp df
  have pkt := framePacket l.pkt (Finmap.Disjoint.symm _ _ dh)
  rw [Finmap.union_comm_of_disjoint (Finmap.Disjoint.symm _ _ dh),
    Finmap.union_comm_of_disjoint (Finmap.Disjoint.symm _ _ df),Finmap.union_assoc] at pkt
  obtain ⟨g,pk,ad,e⟩ := peel pkt ((Finmap.disjoint_union_right ..).mpr ⟨l.dis,af⟩)
  refine ⟨t,xs,ys,zs,p,q,a,g,b,last,⟨⟨?_,heap.trans e,ad,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,
    bf,pk,?_,?_⟩,?_,?_,eq,ord,valid,val,by rw [l.pkt.card,rows_union_card l.dis]⟩
  all_goals simp +decide [t,Store.put,k.nil,k.unit,k.same 0 (by decide),k.same 24 (by decide),
    k.same 25 (by decide),k.same 7 (by decide),k.same 8 (by decide),k.same 9 (by decide),
    k.same 11 (by decide),l.root,l.left,l.right,l.side.shape,l.side.left,l.side.right,l.cur]
