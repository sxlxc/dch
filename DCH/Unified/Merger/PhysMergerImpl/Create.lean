module

public import DCH.Unified.Merger.PhysMergerImpl.Finish
public import DCH.Unified.Merger.MergerReplaceCycle.Create
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit
open MergerReplaceCycle (total scratch native enough)

def createRoutine : Routine total 10 := PhysMergerImpl.finishCreate (n:=scratch) native.val

theorem createRoutine_runs (d : Directory) (I : Inputs) (s : Store total 10)
    (frame : Rows 10) (xs ys : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (stored : DirStored10 d frame I.points)
    (a : Packet10 d frame (s.reg ⟨0,by have := enough;omega⟩) I.left xs)
    (b : Packet10 d frame (s.reg ⟨1,by have := enough;omega⟩) I.right ys)
    (na : xs.Nodup) (nb : ys.Nodup) :
    ∃ t owned out dir loc phi work ads,
      createRoutine.Runs s t work ((C_init+C+1)*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧
      owned.Disjoint frame ∧ out.Disjoint frame ∧ owned.Disjoint out ∧
      out.keys = ads.toFinset ∧ ads.Nodup ∧
      t.reg ⟨9,by have := enough;omega⟩ = .ptr dir ∧ PhysRep d dir I loc phi owned ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0,by have := enough;omega⟩) I.visible ads ∧
      work + phi ≤ (C_init+C+1)*(1+I.left.length+I.right.length) := by
  obtain ⟨u,base,out,band,loc,k,ads,run,hu,df,ofr,sep,keys,nd,ptr,rep,pkt,fee⟩ :=
    native.property enough d I s frame xs ys legal heap stored a b na nb
  obtain ⟨t,h,i,p,w,post⟩ := PhysMergerImpl.finishCreate_runs (n:=scratch) legal stored run ((Nat.le_add_right ..).trans fee)
    (MergerReplaceCycle.certifiedBands rep) hu df ofr sep
    keys nd ptr pkt
  exact ⟨t,h,out,i,loc,p,w,ads,post⟩


end DCH.Unified.Merger.PhysMergerImpl
