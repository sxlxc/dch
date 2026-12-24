module
public import DCH.Unified.Merger.Splitter.JoinedFinish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

def fields : List (Fin 32) := [0,24,25,26,7,8,9,10,11]

structure Layout (v : Regs) (xs ys zs : List Item) (p q : ℕ) (a b h : Rows) : Prop where
  root : OpenShape (v 0) xs p a
  left : v 24 = firstPtr xs
  right : v 25 = lastPtr xs
  len : v 26 = num xs.length
  side : Side v zs q b
  count : v 10 = num zs.length
  cur : v 11 = firstPtr ys
  dis : a.Disjoint b
  pkt : Packet (a ∪ b) ys h

def JoinedRep (w : Word) (es : Entries) (c : ProtectedColoring es.length) (phi : ℕ) (d : Rows) :=
  ∃ v xs ys zs p q a b h, Layout v xs ys zs p q a b h ∧ Spine h v fields w d ∧
    values (xs ++ ys ++ zs) = es ∧ (es.map Prod.fst).Pairwise (· < ·) ∧
    SplitterJoin.Valid c xs.length (xs.length+ys.length) ∧ phi = savedBlocks p q ys.length

variable {s : Mem} {xs ys zs : List Item} {p q phi : ℕ} {a g b f h d : Rows}
  {es : Entries} {c : ProtectedColoring es.length} {w : Word}

theorem JoinedRep.space (u : JoinedRep w es c phi d) :
    d.keys.card ≤ 2*es.length+9 := by
  obtain ⟨v,xs,ys,zs,_,_,_,_,_,l,sp,eq,_⟩ := u
  have card {r x z k} (o : OpenShape r x z k) : k.keys.card ≤ 2*x.length := by
    cases o with
    | empty => simp
    | live m => exact m.card_le
  have := card l.root
  have := card l.side.shape
  have len := size_eq eq
  rw [List.length_append,List.length_append] at len
  rw [sp.card,show fields.length = 9 from rfl,l.pkt.card,rows_union_card l.dis];omega

def pack := Routine.seq 27 (Assignment.routine (.copy 31 11) 10) <|
  Routine.seq 27 (save fields) (sealStep.toRoutine 27)

theorem pack_runs (u : Blocks s xs ys zs p q a g b f)
    (eq : values (xs ++ ys ++ zs) = es) (ord : (es.map Prod.fst).Pairwise (· < ·))
    (valid : SplitterJoin.Valid c xs.length (xs.length+ys.length)) :
    ∃ t d, pack.Runs s t 79 (s.size+9) ∧ t.heap = d ∪ f ∧ d.Disjoint f ∧
      t.reg 29 = .nil ∧ JoinedRep (t.reg 0) es c (savedBlocks p q ys.length) d := by
  obtain ⟨pkt,dis⟩ := u.whole
  obtain ⟨ab,af⟩ := (Finmap.disjoint_union_right ..).mp dis
  have df := (Finmap.disjoint_union_left ..).mpr ⟨af,u.dis⟩
  rw [←Finmap.union_assoc,Finmap.union_comm_of_disjoint df] at pkt
  obtain ⟨h,pk,fd,heap⟩ := peel pkt (Finmap.Disjoint.symm _ _ df)
  rw [Finmap.union_comm_of_disjoint fd] at heap
  let v := s.put 11 (s.reg 31)
  have cp : (Assignment.routine (.copy 31 11) 10).Runs s v 1 s.size := Assignment.runs rfl
  have layout : Layout v.reg xs ys zs p q a b h := by
    refine ⟨?_,?_,?_,?_,⟨?_,?_,?_⟩,?_,?_,ab,pk⟩
    all_goals simp +decide [v,Store.put,u.left.shape,u.left.left,u.left.right,u.left.count,
      u.side.shape,u.side.left,u.side.right,u.count,u.cursor,num]
  obtain ⟨y,d,run,hy,dd,sp,_⟩ := save_runs (s:=v) (is:=fields) heap
    (Finmap.Disjoint.symm _ _ fd) (by decide)
  let t := (y.put 0 (y.reg 31)).put 29 .nil
  have last : (sealStep.toRoutine 27).Runs y t 3 y.size := (Step.sound _ _ rfl).1
  have sz : y.size ≤ s.size+9 := run.output_size
  refine ⟨t,d,(Routine.seq_runs 27 cp (Routine.seq_runs 27 run last)).mono le_rfl
    (by change max s.size (max (s.size+9) y.size) ≤ _;omega),hy,dd,by simp [t,Store.put],
    _,_,_,_,_,_,_,_,_,layout,?_,eq,ord,valid,rfl⟩
  simpa +decide [t,Store.put] using sp

def resetCursors : Micro := .seq (.copy 11 31) (.copy 8 30)
def unpack := Routine.seq 27 (unsealInit.toRoutine 27) <| Routine.seq 27 (load fields) (resetCursors.toRoutine 27)

theorem unpack_runs (rep : JoinedRep (s.reg 0) es c phi d) (heap : s.heap = d ∪ f)
    (dis : d.Disjoint f) :
    ∃ t xs ys zs p q a g b, unpack.Runs s t 82 s.size ∧ Blocks t xs ys zs p q a g b f ∧
      t.reg 4 = s.reg 4 ∧ t.reg 5 = s.reg 5 ∧ values (xs ++ ys ++ zs) = es ∧
      (es.map Prod.fst).Pairwise (· < ·) ∧ SplitterJoin.Valid c xs.length (xs.length+ys.length) ∧
      phi = savedBlocks p q ys.length ∧ d.keys.card = a.keys.card+b.keys.card+ys.length+9 := by
  obtain ⟨v,xs,ys,zs,p,q,a,b,h,l,sp,eq,ord,valid,val⟩ := rep
  let u := ((s.put 31 (s.reg 0)).put 27 .nil).put 28 (.scalar 1)
  have init : (unsealInit.toRoutine 27).Runs s u 5 s.size :=
    (Step.sound _ _ (by simp [unsealInit,Step.seqList,Step.exec,u])).1
  obtain ⟨y,run,hy,dh,k⟩ := load_runs (s:=u) sp heap dis (by simp +decide [u,Store.put]) (by decide)
  have same (i : Fin 32) (m : i ∈ fields) : y.reg i = v i := by
    rw [k i ((show ∀ j ∈ fields, j.val < 30 by decide) i m),ite_eq_left m]
  let t := (y.put 31 (y.reg 11)).put 30 (y.reg 8)
  have last : (resetCursors.toRoutine 27).Runs y t 3 y.size :=
    (Step.sound _ _ (by simp +decide [resetCursors,Step.exec,t,Store.put])).1
  have df : (a ∪ b).Disjoint f := fun i m => dh i (below l.pkt m)
  obtain ⟨af,bf⟩ := (Finmap.disjoint_union_left ..).mp df
  have pkt := framePacket l.pkt (Finmap.Disjoint.symm _ _ dh)
  rw [Finmap.union_comm_of_disjoint (Finmap.Disjoint.symm _ _ dh),
    Finmap.union_comm_of_disjoint (Finmap.Disjoint.symm _ _ df),Finmap.union_assoc] at pkt
  obtain ⟨g,pk,ad,e⟩ := peel pkt ((Finmap.disjoint_union_right ..).mpr ⟨l.dis,af⟩)
  have sz : y.size ≤ s.size := run.output_size
  refine ⟨t,xs,ys,zs,p,q,a,g,b,(Routine.seq_runs 27 init (Routine.seq_runs 27 run last)).mono
    le_rfl (by change max s.size (max s.size y.size) ≤ _;omega),
    ⟨⟨?_,hy.trans e,ad,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,bf,pk,?_,?_⟩,?_,?_,eq,ord,valid,val,
    by rw [sp.card,l.pkt.card,rows_union_card l.dis];rfl⟩
  all_goals simp +decide [t,Store.put,k 27 (by decide),k 28 (by decide),k 4 (by decide),
    k 5 (by decide),u,same 0 (by decide),same 24 (by decide),same 25 (by decide),
    same 26 (by decide),same 7 (by decide),same 8 (by decide),same 9 (by decide),
    same 10 (by decide),same 11 (by decide),l.root,l.left,l.right,l.len,l.side.shape,
    l.side.left,l.side.right,l.count,l.cur,num]

end DCH.Unified.Merger.Splitter.Full
