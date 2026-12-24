module

public import DCH.Unified.Merger.MergerInit.Build
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

abbrev width := 16+Machine.K
abbrev Regs := 48+width+width
abbrev StorePair := Store Regs 10

def firstRoot : Fin (48+width) := Fin.castAdd width (9 : Fin 48)
def rootReg : Fin Regs := Fin.castAdd width firstRoot
def reportReg : Fin Regs := Fin.castAdd width (Fin.castAdd width (0 : Fin 48))

def scanBothRoutine : Routine Regs 10 :=
  Banks.feed (Banks.feed initSourcesRoutine (buildBandRecordsRoutine false) 9 (Machine.low 9))
    (buildBandRecordsRoutine true) firstRoot (Machine.low 9)

def dropBothRoutine : Routine Regs 10 :=
  .seq rootReg (RegisterMap.program releaseBands (Banks.right (48+width) width))
    ((RegisterMap.program releaseBands (Banks.right 48 width)).bank width)

def join (s : Init.State) (l r : State) : StorePair :=
  Banks.store (Banks.store s.reg l.reg l.heap).reg r.reg r.heap

theorem BandRows.inc {s : State} {base : Rows 10} {es : List Event}
    (a : BandRows s base es) : Seed.Contains base s.heap := by
  obtain ⟨h,st,b⟩ := a.parts
  exact fun _ _ lk => b.read _ _ (st.inc _ _ lk)

theorem BandRows.partition {s : State} {base : Rows 10} {es : List Event}
    (a : BandRows s base es) :
    ∃ g, s.heap = g ∪ base ∧ g.Disjoint base ∧
      g.keys.card = es.length + (windows es).length := by
  obtain ⟨h,st,b⟩ := a.parts
  obtain ⟨k,ids,eq,sep,keys,nd,len,_⟩ := st.rows
  obtain ⟨l,ads,heap,dis,key,uniq,size,_⟩ := b.rows
  rw [eq,rows_disjoint_union_right] at dis
  refine ⟨l ∪ k,heap.trans (by rw [eq,rows_union_assoc]),rows_disjoint_union_left.mpr ⟨dis.2,sep⟩,?_⟩
  rw [rows_union_card dis.1,keys,key,List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup uniq,len,size,Nat.add_comm]

theorem dropBoth_runs {s : Init.State} {l r : State} {xs ys : List Event}
    (a : BandRows l s.heap xs) (b : BandRows r l.heap ys) :
    ∃ t, dropBothRoutine.Runs (join s l r) t (14*(xs.length+ys.length)+15) r.size ∧
      t.heap = s.heap ∧ t.reg rootReg = s.reg 9 ∧ t.reg reportReg = s.reg 0 := by
  obtain ⟨u,x,hx,_⟩ := releaseBands_runs b
  obtain ⟨v,y,hy,_⟩ := releaseBands_runs a
  have one := Banks.right_runs (a:=(Banks.store s.reg l.reg l.heap).reg) (b:=r.reg) (h:=r.heap) x
  have two := Banks.right_runs (a:=s.reg) (b:=l.reg) (h:=l.heap) y
  rw [hx] at one
  have le : l.size ≤ r.size := by rw [Store.size,← hx];exact x.output_size
  refine ⟨_,(Routine.seq_runs rootReg one ((RegisterMap.program releaseBands
    (Banks.right 48 width)).bank_runs u.reg two)).mono (by omega) (max_le le_rfl le),hy,?_,?_⟩
  · simp [rootReg,firstRoot,Store.extend,Banks.store]
  simp [reportReg,Store.extend,Banks.store]

def Aligned (I : Inputs) (side : Bool) (z : Params) :=
  let J := evaluated z I
  GateSpec z (J.side side) (J.side (!side)) (events I side) ∧
  List.Forall₂ (Span z) (windows (events I side)) (realBands (J.side side) (J.side (!side)))

def pairRate := 2*bandRate+500

private theorem peak (c f n x y : ℕ) (hx : x ≤ 450*n+f) (hy : y ≤ x+16*n) :
    max (max (450*n+f) (max x (x+16*n))) (max y (y+16*n)) ≤ (2*c+500)*n+f := by
  rw [Nat.add_mul (2*c)];omega

private theorem total (c n k q : ℕ) (h : k+q ≤ 450*n) (hn : 0 < n) :
    k+1+(1+1+c*n)+1+(1+1+c*n)+q ≤ (2*c+500)*n := by
  rw [Nat.add_mul (2*c),Nat.mul_assoc 2];omega

theorem scanBothRoutine_runs (d : Directory) (I : Inputs) (s : StorePair) (frame : Rows 10)
    (aa bb : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (dir : DirStored10 d frame I.points) (left : Packet10 d frame (s.reg reportReg) I.left aa)
    (right : Packet10 d frame (s.reg (Fin.castAdd width (Fin.castAdd width (1 : Fin 48)))) I.right bb) :
    let n := 1+I.left.length+I.right.length
    ∃ u l r owned out root loc work ads,
      scanBothRoutine.Runs s (join u l r) work (pairRate*n+frame.keys.card) ∧
      u.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧ out.Disjoint frame ∧
      owned.Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧ u.reg 9 = .ptr root ∧
      Sources d root I loc owned ∧ BandRows l u.heap (events I false) ∧
      BandRows r l.heap (events I true) ∧
      (join u l r).reg rootReg = .ptr root ∧
      ReportPacket10 d (join u l r).heap loc ((join u l r).reg reportReg) I.visible ads ∧
      work + credit I ∅ 0 ≤ pairRate*n ∧
      (∀ᶠ z in levels, Aligned I false z ∧ Aligned I true z) := by
  let v := s.base (R:=48+width) (K:=width)
  let a := v.base (R:=48) (K:=width)
  obtain ⟨u,owned,out,root,loc,k,ads,run,eq,df,ofr,do',keys,nd,ptr,src,_,pkt,cost⟩ :=
    initSourcesRoutine_runs d I a frame aa bb legal heap dir left right
  have inc : Seed.Contains owned u.heap := by
    rw [eq,rows_union_assoc];exact fun _ _ lk => (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk
  let b := v.extra (R:=48) (K:=width)
  let m : State := Store.put ⟨b,u.heap⟩ (Machine.low 9) (u.reg 9)
  obtain ⟨l,x,al,_,gx⟩ := buildBandRecordsRoutine_runs false m legal src inc
    (by simp [m,Store.put,ptr])
  have one := Banks.feed_runs (b:=b) 9 (Machine.low 9) run x
  have linc : Seed.Contains owned l.heap := fun _ _ lk => al.inc _ _ (inc _ _ lk)
  let c := s.extra (R:=48+width) (K:=width)
  let w := Banks.store u.reg l.reg l.heap
  let j : State := Store.put ⟨c,l.heap⟩ (Machine.low 9) (w.reg firstRoot)
  have wp : w.reg firstRoot = .ptr root := (Banks.left_reg ..).trans ptr
  obtain ⟨r,y,ar,_,gy⟩ := buildBandRecordsRoutine_runs true j legal src linc
    (by simp [j,Store.put,wp])
  have both := Banks.feed_runs (b:=c) firstRoot (Machine.low 9) one y
  have initial : Banks.store (Banks.store a.reg b a.heap).reg c (Banks.store a.reg b a.heap).heap = s := by
    change ((v.base (R:=48) (K:=width)).extend v.extra).extend s.extra = s
    rw [Store.extend_base];exact Store.extend_base _
  rw [initial] at both
  have us := run.output_size
  have ls := x.output_size
  refine ⟨u,l,r,owned,out,root,loc,_,ads,both.mono le_rfl ?_,eq,df,ofr,do',keys,nd,ptr,src,
    al,ar,(Banks.left_reg ..).trans wp,?_,?_,gx.and gy⟩
  · exact peak bandRate _ _ _ _ us ls
  · rw [show (join u l r).reg reportReg = u.reg 0 from
      by simp [join,reportReg]]
    exact Init.report_mono pkt (fun _ _ lk => ar.inc _ _ (al.inc _ _ lk))
  exact total bandRate _ _ _ cost (by omega)
end DCH.Unified.Merger.MergerInit
