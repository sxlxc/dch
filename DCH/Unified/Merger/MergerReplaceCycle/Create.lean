module

public import DCH.Unified.Merger.MergerReplaceCycle.FromInit
public import DCH.Unified.Merger.MergerInit
import Mathlib.Tactic

/-! The native initializer and the index builder share the low registers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerInit
open scoped Classical

abbrev scratch := BuildRegs + 16
abbrev total := regs + scratch

theorem enough : 10 ≤ total := hregs.trans (Nat.le_add_right ..)

theorem width : FullRegs = total := by
  change 48 + BuildRegs + 32 + 16 = 80 + (BuildRegs + 16)
  omega

def Initializes {m : ℕ} (init : Routine m 10) :=
  ∀ (hm : 10 ≤ m) (d : Directory) (I : Inputs) (s : Store m 10)
    (frame : Rows 10) (xs ys : List ℕ), I.Legal → s.heap = frame → DirStored10 d frame I.points →
    Packet10 d frame (s.reg ⟨0,by omega⟩) I.left xs →
    Packet10 d frame (s.reg ⟨1,by omega⟩) I.right ys → xs.Nodup → ys.Nodup →
    ∃ t owned out root loc work ads,
      init.Runs s t work (C_init*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧
      owned.Disjoint frame ∧ out.Disjoint frame ∧ owned.Disjoint out ∧
      out.keys = ads.toFinset ∧ ads.Nodup ∧
      t.reg ⟨9,by omega⟩ = .ptr root ∧ FullMergerState d root I loc owned ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0,by omega⟩) I.visible ads ∧
      work + initPotential I ≤ C_init*(1+I.left.length+I.right.length)

def native : {init : Routine total 10 // Initializes init} :=
  width ▸ (⟨initFullStateRoutine,fun _ => initFullStateRoutine_runs⟩ :
    {init : Routine FullRegs 10 // Initializes init})

def createRoutine : Routine total 10 := MergerReplace.finishCreate (n:=scratch) native.val

theorem createRoutine_runs (d : Directory) (I : Inputs) (s : Store total 10)
    (frame : Rows 10) (xs ys : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (stored : DirStored10 d frame I.points)
    (a : Packet10 d frame (s.reg ⟨0,by have := enough;omega⟩) I.left xs)
    (b : Packet10 d frame (s.reg ⟨1,by have := enough;omega⟩) I.right ys)
    (na : xs.Nodup) (nb : ys.Nodup) :
    ∃ t owned out dir loc phi work ads,
      createRoutine.Runs s t work ((C_init+C)*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ out ∪ frame ∧
      owned.Disjoint frame ∧ out.Disjoint frame ∧ owned.Disjoint out ∧
      out.keys = ads.toFinset ∧ ads.Nodup ∧
      t.reg ⟨9,by have := enough;omega⟩ = .ptr dir ∧ FullRep d dir I loc phi owned ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0,by have := enough;omega⟩) I.visible ads ∧
      work + phi ≤ (C_init+C)*(1+I.left.length+I.right.length) := by
  obtain ⟨u,base,out,band,loc,k,ads,run,hu,df,ofr,sep,keys,nd,ptr,rep,pkt,fee⟩ :=
    native.property enough d I s frame xs ys legal heap stored a b na nb
  obtain ⟨t,h,i,p,w,post⟩ := finishCreate_runs (n:=scratch) stored run fee rep hu df ofr sep
    keys nd ptr pkt
  exact ⟨t,h,out,i,loc,p,w,ads,post⟩

end DCH.Unified.Merger.MergerReplaceCycle
