module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentVisit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate
open TieBookWrapper (Split)
namespace Incident

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {s t : Mem} {ws : List (ℕ × ℕ)} {p q v : Loc}
  {vs xs ys : List Loc} {i a : ℕ} {w u : Word}

def scan := repeatWhileNeq 0 1 8 visit
def routine : TieBookWrapper.Code := .seq 8 ((.clear 1 : Micro).toRoutine 8) scan
def run (b : Bool) := Bands.call (lift routine) (Cell.sitePort b) 8
def both : Bands.Code := .seq (Bands.pin 8) (run false) (run true)

theorem scan_runs (a : Plan s.heap ss) (cur : s.reg 0 = top ss) (nil : s.reg 1 = .nil) :
    ∃ t, scan.Runs s t (27*slots ss+1) s.size ∧ t.heap = applyAll s.heap (batch ss) := by
  induction ss generalizing s with
  | nil => exact ⟨_,whileNeq_done (cur.trans nil.symm),rfl⟩
  | cons z ss ih =>
    obtain ⟨y,one,hp,next_,eq⟩ := visit_runs a.1 cur nil
    obtain ⟨t,two,out⟩ := ih (s:=y) (by rw [hp];exact a.2.move (preserve _ _)) next_ eq
    have live : s.reg 0 ≠ s.reg 1 := by simp [cur,nil,top,firstId,optPtr]
    have sz := one.output_size
    exact ⟨_,(whileNeq_step live one two).mono (by simp [slots];omega) (by omega),
      by simp only [out,hp,batch,List.flatMap_cons,append]⟩

theorem run_one {s : Bank} (a : Plan s.heap ss) (cur : Bands.slot s (Cell.sitePort b) = top ss) :
    ∃ t, (run b).Runs s t (27*slots ss+3+4) s.size ∧
      t.heap = applyAll s.heap (batch ss) ∧ ∀ j, Bands.slot t j = Bands.slot s j := by
  apply Bands.call_runs (Post:=fun m => m.heap = applyAll s.heap (batch ss)) le_rfl
  intro y hp l _
  have go : ((.clear 1 : Micro).toRoutine 8).Runs y (y.put 1 .nil) 1 y.size := (Step.sound _ _ rfl).1
  obtain ⟨t,two,h⟩ := scan_runs (s:=y.put 1 .nil) (by rw [← hp] at a;exact a) (l.trans cur) rfl
  have sz : y.size = s.size := by rw [Store.size,hp];rfl
  have p : (y.put 1 .nil).size = s.size := sz
  exact ⟨_,bank ((Routine.seq_runs 8 go two).mono (by omega) (by omega)),
    by rw [h,← hp];rfl⟩

theorem both_runs {s : Bank} (a : Assembled x h) (files : Log.Files x h)
    (heads : Heads (small s) x) (sp : Split s.heap h f) :
    ∃ t, both.Runs s t (27*slots x.both+15) s.size ∧
      t.heap = applyAll s.heap (batch x.both) ∧ Heads (small t) x := by
  have before_ (d) := (plan (b:=d) (us:=[]) (ss:=x.archive d) a files rfl).move
    (g:=s.heap) (fun _ _ lk => ⟨_,sp.read lk,fun _ _ => rfl⟩)
  obtain ⟨y,one,hp,k⟩ := run_one (b:=false) (s:=s) (before_ _) (heads 4)
  obtain ⟨t,two,e,keep⟩ := run_one (b:=true) (s:=y) (ss:=x.archive true)
    (by rw [hp];exact (before_ true).move (preserve _ _)) ((k 5).trans (heads 5))
  have sz := one.output_size
  refine ⟨_,(Routine.seq_runs _ one two).mono
    (by simp [Data.both,slots];omega) (max_le le_rfl sz),?_,?_⟩
  · simp only [e,hp,Data.both,batch,List.flatMap_append,append]
  intro i
  exact (keep ⟨i.val,by omega⟩).trans ((k ⟨i.val,by omega⟩).trans (heads i))

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
