module

public import DCH.Unified.Merger.CertRefine.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Seed
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (C_pot_ins)
open Splitter (extendCost)
open scoped Classical

/-- Two open splitters in separate banks. The directory and packet ports
remain in the first sixteen registers. -/
structure Indexed (s : State) (d : Directory) (root : ℕ) (I : Inputs) (loc : LocatorTable)
    (core l r f : Rows 10) (p q : ℕ) : Prop where
  rep : CoreRep d root I loc core
  dir : s.reg 9 = .ptr root
  heap : s.heap = r ∪ (l ∪ (core ∪ f))
  sep : core.Disjoint f
  left : Block s false core I.left p l (core ∪ f)
  right : Block s true core I.right q r (l ∪ (core ∪ f))

variable {s : State} {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {core l r f : Rows 10} {p q : ℕ}

namespace Indexed

theorem separate (a : Indexed s d root I loc core l r f p q) :
    (r ∪ (l ∪ core)).Disjoint f := by
  have x := a.left.disjoint
  have y := a.right.disjoint
  simp only [rows_disjoint_union_right] at x y
  exact rows_disjoint_union_left.mpr ⟨y.2.2,rows_disjoint_union_left.mpr ⟨x.2,a.sep⟩⟩

theorem live_space (a : Indexed s d root I loc core l r f p q) :
    (r ∪ (l ∪ core)).keys.card ≤ 4*(I.left.length+I.right.length)+1 := by
  have x := a.left.disjoint
  have y := a.right.disjoint
  simp only [rows_disjoint_union_right] at x y
  rw [rows_union_card (rows_disjoint_union_right.mpr ⟨y.1,y.2.1⟩),rows_union_card x.1,
    a.rep.live_space]
  have left := a.left.space
  have right := a.right.space
  omega

theorem locator_base (a : Indexed s d root I loc core l r f p q) :
    ∀ x ∈ I.visible, ∃ row, (r ∪ (l ∪ core)).lookup (loc.locate x) = some row ∧
      row 0 = .ptr (d.base x) := by
  have dl := a.left.disjoint
  have dr := a.right.disjoint
  simp only [rows_disjoint_union_right] at dl dr
  intro x m
  obtain ⟨v,rd,b⟩ := a.rep.locator_base x m
  exact ⟨v,under (rows_disjoint_union_right.mpr ⟨dr.1,dr.2.1⟩) (under dl.1 rd),b⟩

theorem closed_ptrs (a : Indexed s d root I loc core l r f p q) :
    ∀ i row, (r ∪ (l ∪ core)).lookup i = some row →
      ∀ j : Fin 10, ∀ b, row j = .ptr b →
        b ∈ (r ∪ (l ∪ core)).keys ∨ ∃ x ∈ I.points, b = d.base x := by
  intro i row rd j b ptr
  simp only [Finmap.keys_union,Finset.mem_union]
  by_cases mr : i ∈ r
  · rw [Finmap.lookup_union_left mr] at rd
    rcases a.right.closed rd j b ptr with h|h
    · exact .inl (.inl h)
    exact .inl (.inr (.inr h))
  rw [Finmap.lookup_union_right mr] at rd
  by_cases ml : i ∈ l
  · rw [Finmap.lookup_union_left ml] at rd
    exact .inl (.inr (a.left.closed rd j b ptr))
  rw [Finmap.lookup_union_right ml] at rd
  exact (a.rep.closed_ptrs i row rd j b ptr).imp_left fun m => .inr (.inr m)

end Indexed

def indexRoutine : Code := .seq 8 (call false) (call true)

theorem indexRoutine_runs (rep : CoreRep d root I loc core) (legal : I.Legal)
    (heap : s.heap = core ∪ f) (sep : core.Disjoint f) (dir : s.reg 9 = .ptr root) :
    ∃ t a b x y w, indexRoutine.Runs s t w (s.size + 2*(I.left.length+I.right.length) + 2) ∧
      Indexed t d root I loc core a b f x y ∧ t.reg 0 = s.reg 0 ∧
      w + C_pot_ins*(x+y) ≤ (extendCost+8)*(I.left.length+I.right.length) + 35 := by
  have inc : Contains core s.heap := by
    intro i v rd
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  obtain ⟨u,x,a,k,left,hu,bl,cl,keep⟩ := call_runs rep legal s false inc dir
  have more : Contains core u.heap := by
    intro i v rd
    rw [hu];exact under bl.disjoint (inc _ _ rd)
  obtain ⟨t,y,b,m,right,ht,br,cr,save⟩ := call_runs rep legal u true more
    ((keep 9 (outside (by decide) false)).trans dir)
  have size := left.output_size
  simp only [Inputs.side,Bool.false_eq_true,↓reduceIte] at size left right bl br cl cr
  have ptr := (save 9 (outside (by decide) true)).trans ((keep 9 (outside (by decide) false)).trans dir)
  have stable := bl.stable (t:=t) (fun i => save _ (between i))
  rw [hu,heap] at ht br
  rw [heap] at stable
  refine ⟨t,a,b,x,y,k+1+m,(Routine.seq_runs 8 left right).mono le_rfl (by omega),
    ⟨rep,ptr,ht,sep,stable,br⟩,(save 0 (outside (by decide) true)).trans
      (keep 0 (outside (by decide) false)),?_⟩
  rw [Nat.mul_add,Nat.mul_add (extendCost+8)];omega

private theorem packet_extend {w : Word} {xs : List Point} {ads : List ℕ}
    (pkt : ReportPacket10 d f loc w xs ads) (sep : l.Disjoint f) :
    ReportPacket10 d (l ∪ f) loc w xs ads := by
  induction xs generalizing w ads with
  | nil => cases ads <;> exact pkt
  | cons x xs ih =>
    cases ads with
    | nil => exact pkt
    | cons i ads =>
      obtain ⟨eq,row,rd,b,p,tail⟩ := pkt
      exact ⟨eq,row,under sep rd,b,p,ih tail⟩

def createIndexedRoutine : Code := .seq 8 (createMergerCoreRoutine.bank 64) indexRoutine

theorem createIndexedRoutine_runs (d : Directory) (I : Inputs) (s : State)
    (frame : Rows 10) (aa bb : List ℕ)
    (legal : I.Legal) (heap : s.heap = frame) (dir : DirStored10 d frame I.points)
    (left : Packet10 d frame (s.reg 0) I.left aa) (right : Packet10 d frame (s.reg 1) I.right bb) :
    ∃ t a l r out root loc p q work ads,
      createIndexedRoutine.Runs s t work (frame.keys.card + 6*(1+I.left.length+I.right.length)) ∧
      Indexed t d root I loc a l r (out ∪ frame) p q ∧
      t.heap = (r ∪ (l ∪ a)) ∪ out ∪ frame ∧ (r ∪ (l ∪ a)).Disjoint frame ∧
      out.Disjoint frame ∧ (r ∪ (l ∪ a)).Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧
      ReportPacket10 d t.heap loc (t.reg 0) I.visible ads ∧
      work + C_pot_ins*(p+q) ≤ (extendCost+184)*(1+I.left.length+I.right.length) := by
  obtain ⟨u,a,out,root,loc,ads,run,hu,da,df,ao,keys,nd,ptr,rep,pkt⟩ :=
    createMergerCoreRoutine_runs d I (s.base (R:=16) (K:=64)) frame aa bb legal heap dir left right
  let extra := s.extra (R:=16) (K:=64)
  have go := createMergerCoreRoutine.bank_runs extra run
  unfold extra at go
  rw [Store.extend_base] at go
  let z : State := u.extend extra
  have low (i : Fin 16) : z.reg (Fin.castAdd 64 i) = u.reg i := by simp [z,Store.extend]
  have zh : z.heap = a ∪ (out ∪ frame) := hu.trans (rows_union_assoc ..)
  have top : z.reg 9 = .ptr root := (low 9).trans ptr
  obtain ⟨t,l,r,p,q,w,index,both,first,fee⟩ :=
    indexRoutine_runs rep legal zh (rows_disjoint_union_right.mpr ⟨ao,da⟩) top
  have size : z.size ≤ frame.keys.card + 4 * (1 + I.left.length + I.right.length) := go.output_size
  obtain ⟨dout,dframe⟩ := rows_disjoint_union_right.mp both.separate
  refine ⟨t,a,l,r,out,root,loc,p,q,_,ads,(Routine.seq_runs 8 go index).mono le_rfl
    (by omega),both,by simp only [both.heap,rows_union_assoc],dframe,df,dout,keys,nd,?_,?_⟩
  · have packet : ReportPacket10 d (a ∪ (out ∪ frame)) loc (z.reg 0) I.visible ads := by
      rw [← zh,show z.reg 0 = u.reg 0 from low 0]; exact pkt
    rw [first,both.heap]
    exact packet_extend (packet_extend packet both.left.disjoint) both.right.disjoint
  rw [show 1+I.left.length+I.right.length = 1+(I.left.length+I.right.length) by omega,
    Nat.mul_add (extendCost+184),Nat.add_mul extendCost 184 (I.left.length+I.right.length)]
  rw [Nat.add_mul extendCost 8] at fee
  omega

end DCH.Unified.Merger.CertRefine.Seed
