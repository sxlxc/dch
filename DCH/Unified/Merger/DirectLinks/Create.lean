module

public import DCH.Unified.Merger.DirectLinks.Created
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open MergerInit
open MergerReplaceCycle (total scratch enough)

def createDirectRoutine : Routine total 10 :=
  .seq 8 PhysMergerImpl.createRoutine (wireDirectLinksRoutine.bank scratch)

theorem createDirectRoutine_runs (d : Directory) (I : Inputs) (s : Store total 10)
    (frame : Rows 10) (xs ys : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (stored : DirStored10 d frame I.points)
    (a : Packet10 d frame (s.reg ⟨0,by have := enough;omega⟩) I.left xs)
    (b : Packet10 d frame (s.reg ⟨1,by have := enough;omega⟩) I.right ys)
    (na : xs.Nodup) (nb : ys.Nodup) :
    ∃ t owned out dir loc phi work ads,
      createDirectRoutine.Runs s t work ((C_init+C+1)*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧
      owned.Disjoint frame ∧ out.Disjoint frame ∧ owned.Disjoint out ∧
      out.keys = ads.toFinset ∧ ads.Nodup ∧
      t.reg ⟨9,by have := enough;omega⟩ = .ptr dir ∧ DirectLocatorInv d dir I loc phi owned ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0,by have := enough;omega⟩) I.visible ads ∧
      work + phi ≤ (C_init+C+74)*(1+I.left.length+I.right.length) := by
  obtain ⟨u,base,out,i,loc,phi,work,ads,go,hu,df,ofr,sep,keys,nd,ptr,⟨as,bs,start⟩,pkt,fee⟩ :=
    createRoutine_fresh d I s frame xs ys legal heap stored a b na nb
  obtain ⟨v,g,run,hv,_,gf,ds,top,rep,report⟩ := wireDirectLinksRoutine_runs
    (s:=u.base (R:=regs) (K:=scratch)) start hu df sep keys ptr pkt
  let t := v.extend (u.extra (R:=regs) (K:=scratch))
  have low (j : Fin regs) : t.reg (Fin.castAdd scratch j) = v.reg j := by
    simp [t,Store.extend]
  have lift := wireDirectLinksRoutine.bank_runs (u.extra (R:=regs) (K:=scratch)) run
  rw [Store.extend_base] at lift
  have sz : (u.base (R:=regs) (K:=scratch)).size = u.size := rfl
  have le := go.output_size
  refine ⟨t,g,out,i,loc,phi,_,ads,(Routine.seq_runs 8 go lift).mono le_rfl (by omega),
    hv,gf,ofr,ds,keys,nd,(low 9).trans top,rep,?_,?_⟩
  · rw [show t.reg ⟨0,by unfold regs;omega⟩ = v.reg 0 from low 0]
    exact report
  rw [Nat.add_mul] at fee ⊢;omega

end DCH.Unified.Merger.DirectLinks
