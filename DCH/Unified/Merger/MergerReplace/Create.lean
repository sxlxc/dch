module

public import DCH.Unified.Merger.MergerReplace.Publish
public import DCH.Unified.Merger.MergerReplace.ReportLink
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


/-- The initializer can reserve any number of additional scratch registers.
The upgrade uses only the first eighty. -/
def finishCreate {n : ℕ} (init : Routine (regs+n) 10) :=
  Routine.seq 8 init (upgradeInitRoutine.bank n)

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
theorem finishCreate_runs {n : ℕ} {init : Routine (regs+n) 10} {d : Directory}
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
      (finishCreate init).Runs s t work
        ((rate+C+1)*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧ out.Disjoint frame ∧
      owned.Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧
      t.reg ⟨9,by unfold regs;omega⟩ = .ptr dir ∧ MergerRep d dir I loc phi owned ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0,by unfold regs;omega⟩) I.visible ads ∧
      work + phi ≤ (rate+C+1)*(1+I.left.length+I.right.length) := by
  rw [rows_union_assoc] at heap
  have dis := rows_disjoint_union_right.mpr ⟨sep,df⟩
  obtain ⟨v,owned,dir,phi,w,run,hv,away,top,keep,inc,ready,cost⟩ :=
    upgradeInitRoutine_runs (u.base (R:=regs) (K:=n)) rep legal heap dis (extendDir ofr stored) ptr
  let extra := u.extra (R:=regs) (K:=n)
  let t := v.extend extra
  have go := upgradeInitRoutine.bank_runs extra run
  unfold extra at go
  rw [Store.extend_base] at go
  have low (i : Fin regs) : t.reg (Fin.castAdd n i) = v.reg i := by simp [t,Store.extend]
  have sz : out.keys.card ≤ I.left.length + I.right.length := by
    rw [keys,List.toFinset_card_of_nodup nd,packet_length pkt]
    exact count I
  obtain ⟨dl,dr⟩ := rows_disjoint_union_right.mp away
  rw [rows_union_card ofr] at go
  refine ⟨t,owned,dir,phi,_,(Routine.seq_runs 8 start go).mono le_rfl ?_,
    hv.trans (rows_union_assoc ..).symm,dr,ofr,dl,keys,nd,(low 9).trans top,ready,?_,?_⟩
  · rw [Nat.add_mul,Nat.add_mul];omega
  · rw [show t.reg ⟨0,by unfold regs;omega⟩ = u.reg ⟨0,by unfold regs;omega⟩ from (low 0).trans keep]
    apply Report.movePacket pkt
    intro i m
    have hit : i ∈ out := Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)
    have mem : i ∈ out ∪ frame := Finmap.mem_union.mpr (.inl hit)
    obtain ⟨r,l⟩ := Finmap.mem_iff.mp mem
    exact (inc _ _ l).trans (by rw [heap];exact (under dis l).symm)
  rw [Nat.add_mul,Nat.add_mul];omega

end DCH.Unified.Merger.MergerReplace
