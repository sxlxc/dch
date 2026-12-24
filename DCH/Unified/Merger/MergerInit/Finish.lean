module

public import DCH.Unified.Merger.MergerInit.Materialize
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Pipeline

abbrev Total := Width+16
def io (i : Fin 48) := Fin.castAdd 16 (old i)
def wiring : List (Connect.Link Width 16) :=
  [(old 9,9),(node 3,3),(node 4,4),(node 5,5),(node 6,6),(node 7,7),(node 8,8),(node 9,10)]
def write := Init.attach.toRoutine 8
def finish : Routine Total 10 := .seq (Banks.right Width 16 8) (Connect.wire 8 wiring)
  (RegisterMap.program write (Banks.right Width 16))

structure Result (d : Directory) (I : Inputs) (frame : Rows 10) (s : Store Total 10) : Prop where
  rows : ∃ owned out root loc ads, s.heap = owned ∪ out ∪ frame ∧
    owned.Disjoint frame ∧ out.Disjoint frame ∧ owned.Disjoint out ∧
    out.keys = ads.toFinset ∧ ads.Nodup ∧ s.reg (io 9) = .ptr root ∧
    FullMergerState d root I loc owned ∧
    ReportPacket10 d s.heap loc (s.reg (io 0)) I.visible ads

private theorem prepare {I : Inputs} {e h : Rows 10} {r : Fin Width → Word}
    (b : Fin 16 → Word) (l : Native.Data I (fun i => r (node i)) e) :
    let u : Mem := ⟨Connect.load r b wiring,h⟩
    u.reg 9 = r (old 9) ∧ Native.Data I (Init.heads u) e := by
  refine ⟨by simp +decide [Connect.load,wiring],l.congr ?_⟩
  intro i z;fin_cases i <;> simp +decide [Init.heads,Connect.load,wiring] at z ⊢

theorem finish_runs {d : Directory} {I : Inputs} {frame h : Rows 10} {r : Fin Width → Word}
    (b : Fin 16 → Word) (legal : I.Legal) (dir : DirStored10 d frame I.points)
    (a : Ready d I frame r h) :
    ∃ t, finish.Runs (Banks.store r b h) t 30 h.keys.card ∧ Result d I frame t := by
  obtain ⟨root,loc,base,extra,out,ads,ptr,src,l,sep,eq,df,ofr,keys,nd,pkt⟩ := a.rows
  let u : Mem := ⟨Connect.load r b wiring,h⟩
  obtain ⟨p,data⟩ := prepare (h:=h) b l
  have ds : DirStored10 d (out ∪ frame) I.points := by
    refine ⟨fun q m => ?_,dir.2⟩
    obtain ⟨row,lk,y⟩ := dir.1 q m
    exact ⟨row,under ofr lk,y⟩
  obtain ⟨v,o,go,_,hv,dis,rep⟩ := publish_runs (s:=u) legal src a.geom data sep
    eq df (p.trans ptr) ds
  have last : write.Runs ⟨Connect.load r b wiring,h⟩ v 13 h.keys.card := go
  have all := Routine.seq_runs (Banks.right Width 16 8) (Connect.wire_runs 8 r b h wiring)
    (Banks.right_runs last)
  obtain ⟨do',df'⟩ := rows_disjoint_union_right.mp dis
  refine ⟨_,all.mono (by rw [show wiring.length = 8 by rfl]) (by simp),o,out,root,loc,ads,
    hv.trans (rows_union_assoc ..).symm,df',ofr,do',keys,nd,(Banks.left_reg ..).trans ptr,rep,?_⟩
  rw [io,Banks.left_reg]
  apply Init.report_mono pkt
  change Seed.Contains out v.heap
  rw [hv]
  exact fun _ _ lk => under dis ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk)

end Pipeline
end DCH.Unified.Merger.MergerInit
