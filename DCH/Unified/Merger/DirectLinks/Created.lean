module

public import DCH.Unified.Merger.DirectLinks.Initial
public import DCH.Unified.Merger.DirectLinks.Wire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Start
private theorem packet_length {d : Directory} {h : Rows 10} {loc : LocatorTable}
    {w : Word} {ps : List Point} {ads : List ℕ} (a : ReportPacket10 d h loc w ps ads) :
    ads.length = ps.length := by
  induction ps generalizing w ads with
  | nil => cases ads with | nil => rfl | cons => contradiction
  | cons p ps ih =>
    cases ads with
    | nil => contradiction
    | cons i ads =>
      obtain ⟨_,_,_,_,_,tl⟩ := a
      exact congrArg Nat.succ (ih tl)

private theorem count (I : Inputs) : I.visible.length ≤ I.left.length+I.right.length := by
  have sub : I.visible.toFinset ⊆ I.points :=
    fun _ p => Tie.visible_point (List.mem_toFinset.mp p)
  have bound := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (Tie.Book.nodup I)] at bound
  exact bound.trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))

/-- Compose a framed band initialization run with the physical upgrade.
The fresh index and its header remain disjoint from the caller's report. -/
theorem finish_open {n : ℕ} {init : Routine (regs+n) 10} {d : Directory}
    {s u : Store (regs+n) 10} {I : Inputs} {loc : LocatorTable} {base out frame : Rows 10}
    {ads : List ℕ} {band k rate : ℕ} (legal : I.Legal) (stored : DirStored10 d frame I.points)
    (start : init.Runs s u k (rate*(1+I.left.length+I.right.length)+frame.keys.card))
    (fee : k ≤ rate*(1+I.left.length+I.right.length))
    (rep : CertifiedBands d band I loc base)
    (heap : u.heap = base ∪ out ∪ frame) (df : base.Disjoint frame)
    (ofr : out.Disjoint frame) (sep : base.Disjoint out) (keys : out.keys = ads.toFinset)
    (nd : ads.Nodup) (ptr : u.reg ⟨9,by unfold regs;omega⟩ = .ptr band)
    (pkt : ReportPacket10 d u.heap loc (u.reg ⟨0,by unfold regs;omega⟩) I.visible ads) :
    ∃ t owned dir phi work,
      (PhysMergerImpl.finishCreate init).Runs s t work
        ((rate+C+1)*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧ out.Disjoint frame ∧
      owned.Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧
      t.reg ⟨9,by unfold regs;omega⟩ = .ptr dir ∧ (∃ xs ys, Fresh d dir I loc phi owned xs ys) ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0,by unfold regs;omega⟩) I.visible ads ∧
      work + phi ≤ (rate+C+1)*(1+I.left.length+I.right.length) := by
  rw [rows_union_assoc] at heap
  have dis := rows_disjoint_union_right.mpr ⟨sep,df⟩
  obtain ⟨v,owned,dir,phi,w,run,hv,away,top,keep,inc,ready,opened,cost⟩ :=
    attach_open (u.base (R:=regs) (K:=n)) rep legal heap dis (extendDir ofr stored) ptr
  let extra := u.extra (R:=regs) (K:=n)
  let t := v.extend extra
  have go := attachRoutine.bank_runs extra run
  unfold extra at go
  rw [Store.extend_base] at go
  have low (i : Fin regs) : t.reg (Fin.castAdd n i) = v.reg i := by simp [t,Store.extend]
  have sz : out.keys.card ≤ I.left.length + I.right.length := by
    rw [keys,List.toFinset_card_of_nodup nd,packet_length pkt]
    exact count I
  obtain ⟨dl,dr⟩ := rows_disjoint_union_right.mp away
  rw [rows_union_card ofr] at go
  refine ⟨t,owned,dir,phi,_,(Routine.seq_runs 8 start go).mono le_rfl ?_,
    hv.trans (rows_union_assoc ..).symm,dr,ofr,dl,keys,nd,(low 9).trans top,opened.fresh ready,?_,?_⟩
  · rw [Nat.add_mul,Nat.add_mul];omega
  · rw [show t.reg ⟨0,by unfold regs;omega⟩ = u.reg ⟨0,by unfold regs;omega⟩ from (low 0).trans keep]
    apply Report.movePacket pkt
    intro i m
    have hit : i ∈ out := Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)
    have mem : i ∈ out ∪ frame := Finmap.mem_union.mpr (.inl hit)
    obtain ⟨r,l⟩ := Finmap.mem_iff.mp mem
    exact (inc _ _ l).trans (by rw [heap];exact (under dis l).symm)
  rw [Nat.add_mul,Nat.add_mul];omega



end Start

open MergerInit
open MergerReplaceCycle (total scratch native enough)

theorem createRoutine_fresh (d : Directory) (I : Inputs) (s : Store total 10)
    (frame : Rows 10) (xs ys : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (stored : DirStored10 d frame I.points)
    (a : Packet10 d frame (s.reg ⟨0,by have := enough;omega⟩) I.left xs)
    (b : Packet10 d frame (s.reg ⟨1,by have := enough;omega⟩) I.right ys)
    (na : xs.Nodup) (nb : ys.Nodup) :
    ∃ t owned out dir loc phi work ads,
      PhysMergerImpl.createRoutine.Runs s t work ((C_init+C+1)*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧
      owned.Disjoint frame ∧ out.Disjoint frame ∧ owned.Disjoint out ∧
      out.keys = ads.toFinset ∧ ads.Nodup ∧
      t.reg ⟨9,by have := enough;omega⟩ = .ptr dir ∧ (∃ xs ys, Fresh d dir I loc phi owned xs ys) ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0,by have := enough;omega⟩) I.visible ads ∧
      work + phi ≤ (C_init+C+1)*(1+I.left.length+I.right.length) := by
  obtain ⟨u,base,out,band,loc,k,ads,run,hu,df,ofr,sep,keys,nd,ptr,rep,pkt,fee⟩ :=
    native.property enough d I s frame xs ys legal heap stored a b na nb
  obtain ⟨t,h,i,p,w,post⟩ := Start.finish_open (n:=scratch) legal stored run ((Nat.le_add_right ..).trans fee)
    (MergerReplaceCycle.certifiedBands rep) hu df ofr sep
    keys nd ptr pkt
  exact ⟨t,h,out,i,loc,p,w,ads,post⟩

end DCH.Unified.Merger.DirectLinks
