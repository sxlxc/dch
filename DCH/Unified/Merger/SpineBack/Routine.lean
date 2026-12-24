module
public import DCH.Unified.Merger.SpineBack.Restore
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open DisjointCoreBack DisjointCoreFront MergerCharges
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (values delivered Returned)

variable {d : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {q : Point}
  {side flip : Bool} {L : List Point} {u u' : Name} {p : Plan}
  {k workFront workTP : ℕ} {f : Heap} {w : Window}

def R_spine_back := R_back + R_refresh
theorem room : 10 ≤ R_spine_back := DisjointCoreBack.room.trans (Nat.le_add_right ..)

def spineBackRoutine (flip : Bool) : Routine R_spine_back 10 :=
  Banks.join (backCoreRoutine flip) refreshSpineRoutine 8

/-- The two nullable exterior pointers are supplied by the extraction bank.
The remaining pointers are the heads and exclusive stops of the local walks. -/
def fromSaved (w : Window) (s : ArchivePath.State) : Fin R_refresh → Word :=
  Function.update (Function.update w.args 34 (s.reg 7)) 50 (s.reg 6)

theorem savedArgs {s : ArchivePath.State} {h j : Heap} (a : Handoff w s r h j) :
    fromSaved w s = w.args := by
  have l : s.reg 7 = w.args 34 := a.before
  have e : s.reg 6 = w.args 50 := by
    rw [a.after]
    change front w.right = optPtr w.right.reverse.getLast?
    simp [front]
  rw [fromSaved,l,e,Function.update_eq_self,Function.update_eq_self]

def SpineBackInput.input (a : SpineBackInput d r I K side q L J G flip u u' k workFront workTP p f w) (regs : Fin R_core → Word) :
    Store R_spine_back 10 := Banks.store (p.input regs).reg (fromSaved w a.saved) p.start.heap

def Output (flip : Bool) (d : Directory) (I J : Inputs) (G : Finset Point)
    (q : Point) (u : Name) (heap h f : Heap) (ret : Word) :=
  if flip then heap = h ∪ f ∧ h.Disjoint f ∧ ret = .ptr (u q)
  else Returned (values d J G u) heap h f ret (delivered I J q)

theorem frameReturn {t : Store R_back 10} {h : Heap}
    (a : Return flip d I J G q u' t h f) :
    ∃ b, Split t.heap h b ∧ ∀ heap j, Split heap j b →
      Output flip d I J G q u' heap j f (t.reg zero) := by
  cases flip
  · obtain ⟨tape,eq,sep,off,report⟩ := (show Returned _ _ _ _ _ _ from a).parts
    obtain ⟨sp,af⟩ := Split.swap ⟨eq,sep⟩ off
    refine ⟨_,sp,fun heap j part => ?_⟩
    obtain ⟨final,hf⟩ := part.swap af
    exact ⟨tape,final.eq,final.sep,hf,report⟩
  obtain ⟨eq,sep,ret⟩ := (show t.heap = h ∪ f ∧ h.Disjoint f ∧ t.reg zero = .ptr (u' q) from a)
  exact ⟨f,⟨eq,sep⟩,fun _ _ part => ⟨part.eq,part.sep,ret⟩⟩

theorem backBound (a : SpineBackInput d r I K side q L J G flip u u' k workFront workTP p f w)
    (regs : Fin R_core → Word) :
    ∃ t k' h' workBack, (spineBackRoutine flip).Runs (a.input regs) t workBack
      (p.size+(delivered I J q).length) ∧
      t.reg ⟨9,by have := room;omega⟩ = .ptr r ∧ SpineCoreRep d r J G u' k' h' ∧
      (if flip then t.heap = h' ∪ f ∧ h'.Disjoint f ∧ t.reg ⟨0,by have := room;omega⟩ = .ptr (u' q)
       else Returned (values d J G u') t.heap h' f (t.reg ⟨0,by have := room;omega⟩) (delivered I J q)) ∧
      (∀ z ∈ I.visible, z ≠ q → u' z = u z) ∧
      workFront+workTP+workBack+k' ≤ k+C_back*units I J L := by
  obtain ⟨t,qs,rs,H,h,run,root,out,done,ready⟩ := pipeline_runs a.toStages regs a.last
  obtain ⟨report,sep⟩ := returned (t:=t) a.edit out
  obtain ⟨y,base,tab,g,live,logic,dir,entry,stable,paid⟩ := restore a done ready sep
  obtain ⟨b,part,finish_⟩ := frameReturn report
  obtain ⟨z,j,last,sp,ov,header,_⟩ := refreshSpine_runs live logic entry part
  have full := (Banks.runs 8 run last).mono
    le_rfl (max_le le_rfl run.output_size)
  rw [SpineBackInput.input,savedArgs a.hand]
  have output := finish_ _ _ sp
  have ret := Banks.left_reg t.reg z.reg z.heap zero
  rw [←ret] at output
  refine ⟨_,charge J y,j,_,full,(Banks.left_reg t.reg z.reg z.heap rootPort).trans
    (root.trans (congrArg Word.ptr a.root)),⟨y,base,tab,g,live,logic,dir,rfl,ov,header⟩,
    output,stable,?_⟩
  exact paid

end DCH.Unified.Merger.SpineBack
