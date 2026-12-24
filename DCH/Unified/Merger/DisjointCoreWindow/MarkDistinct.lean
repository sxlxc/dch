module
public import DCH.Unified.Merger.DisjointCoreWindow.Deduplicate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open FingerTree24Mut (Step)
open SymbolicApply

def markDistinct : Routine MarkRegs 10 :=
  .seq nilReg (dedup.toRoutine nilReg) markPatchRoutine

def markDistinctRoutine : Routine R_win 10 :=
  .seq (win 8) (loadCandidates.toRoutine (win 8)) (RegisterMap.program markDistinct markBank)

def ownerWord (l m r : Choice) := expectedOwnerWord (dropSame l m) m (third l m r)

variable {l m r : Choice} {h : Heap} {s : Store R_win 10} {ps : MarkList}

structure Marked (l m r : Choice) (h g : Heap) (ps : MarkList) : Prop where
  keys : g.keys = h.keys
  distinct : ((choices l m r).map Prod.fst).Nodup
  count : (choices l m r).length ≤ 3
  nodes : (ps.map Prod.fst).Nodup
  away : ∀ i ∉ ps.map Prod.fst, g.lookup i = h.lookup i
  rows : ∀ p ∈ ps, ∃ row, h.lookup p.1 = some row ∧
    g.lookup p.1 = some (Function.update row 3 (ownerWord l m r p.2))

theorem mark_exact (patch : PatchListRows h (patchNextWord ps) ps) (l m r : Choice) :
    Marked l m r h (patchMarkedHeap (dropSame l m) m (third l m r) h ps) ps := by
  have nd : (ps.map Prod.fst).Nodup := by
    cases ps with
    | nil => simp
    | cons => obtain ⟨_,_,_,_,_,_,_,_,n⟩ := patch;exact n
  have live : ∀ p ∈ ps, ∃ row, h.lookup p.1 = some row := by
    clear nd
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨_,row,rd,_,_,_,next,tail,_⟩ := patch
      intro q m
      rcases List.mem_cons.mp m with rfl|mem
      · exact ⟨_,rd⟩
      exact ih (next ▸ tail) _ mem
  refine ⟨patchMarkedHeap_keys ..,choices_distinct ..,small ..,nd,
    fun _ off => patchMarkedHeap_lookup_not_mem _ _ _ _ _ off,?_⟩
  intro p mp
  obtain ⟨row,rd⟩ := live p mp
  exact ⟨row,rd,patchMarkedHeap_lookup_mem _ _ _ h ps nd mp rd⟩

theorem markDistinctRoutine_runs (cur : s.reg (win 34) = patchNextWord ps)
    (patch : PatchListRows s.heap (patchNextWord ps) ps)
    (left : CandStored s.heap (s.reg (win 45)) l)
    (mid : CandStored s.heap (s.reg (win 46)) m)
    (right : CandStored s.heap (s.reg (win 47)) r) :
    ∃ t, markDistinctRoutine.Runs s t (27 + ps.length * (markStepClock + 2)) s.size ∧
      Marked l m r s.heap t.heap ps ∧
      t.reg (markBank centerAliveReg) =
        .scalar (if centerSurvived (dropSame l m) m (third l m r) ps then 1 else 0) ∧
      ∀ i, t.reg (win i) = s.reg (win i) := by
  obtain ⟨y,load,hp,save,start,a,b,c⟩ := loadCandidates_exec s
  let w := RegisterMap.gather markBank y
  have eq : w.heap = s.heap := hp
  have left' : CandStored w.heap (w.reg cand0Reg) l := by rw [eq];exact a.symm ▸ left
  have mid' : CandStored w.heap (w.reg cand1Reg) m := by rw [eq];exact b.symm ▸ mid
  have right' : CandStored w.heap (w.reg cand2Reg) r := by rw [eq];exact c.symm ▸ right
  obtain ⟨ev,top,l',m',r'⟩ := dedup_exec left' mid' right'
  let u := filtered w l m r
  have first : (dedup.toRoutine nilReg).Runs w u 8 w.size := (Step.sound _ _ ev).1
  have heap : u.heap = s.heap := hp
  obtain ⟨v,go,res,_,_,_,_,alive,_⟩ := markPatchRoutine_runs u ps _ _ _
    (top.trans (start.trans cur)) l' m' r' (by rw [heap];exact patch)
  have run : markDistinct.Runs w v (19 + ps.length * (markStepClock + 2)) w.size :=
    (Routine.seq_runs nilReg first go).mono (by unfold markInitClock;omega)
      (max_le le_rfl first.output_size)
  have call := RegisterMap.runs _ markBank y.reg run
  unfold w at call
  rw [RegisterMap.store_gather] at call
  have init : (loadCandidates.toRoutine (win 8)).Runs s y 7 s.size := (Step.sound _ _ load).1
  rw [heap] at res
  refine ⟨_,(Routine.seq_runs (win 8) init call).mono (by omega) (max_le le_rfl init.output_size),
    ?_,(RegisterMap.inside markBank y.reg v.reg _).trans alive,?_⟩
  · change Marked _ _ _ _ v.heap _
    rw [res];exact mark_exact patch _ _ _
  intro i
  exact (RegisterMap.outside markBank y.reg v.reg (fun j => (separate_mark i j).symm)).trans (save i)

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
