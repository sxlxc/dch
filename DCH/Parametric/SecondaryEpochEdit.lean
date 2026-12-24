module

public import DCH.Parametric.SecondaryDensity
import Mathlib.Tactic

/-! A resident epoch agrees with the global rebuilding rule after every
native edit. The deletion that triggers normalization already rebuilt
the chart from precisely the surviving input rows. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.SecondaryHeader
open PointerMachine Incremental
open Incremental.ResidentBase (Image legal edited editCost)
open scoped Classical

def nextHistory (erase : Bool) (n live : ℕ) := if erase then resetCount n live else n+1
def epochPrice (erase : Bool) (live : ℕ) := editCost erase live+(if erase then 3*live+20 else 0)
def epochEdit (erase : Bool) := if erase then Routine.seq 6 (edit true) census else edit false

theorem epoch_history (e : Rebuild.Epoch) (erase : Bool) :
    nextHistory erase e.history (if erase then e.live-1 else e.live+1) =
      (if erase then e.delete else e.insert).history := by
  cases erase
  · rfl
  · by_cases due : 2*(e.live-1)≤e.history <;> simp [nextHistory,resetCount,Rebuild.Epoch.delete,Rebuild.Epoch.rebuildDue,due]

theorem epochEdit_runs (s : Mem) {r a v n} (rep : At s.heap r a v n) (erase : Bool) (p : Point)
    (ok : legal erase p v.points) (ptr : s.reg 0=.ptr r) (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ t w k,(epochEdit erase).Runs s t k (s.size+7+6*v.points.card) ∧ At t.heap r a w (nextHistory erase n w.points.card) ∧
      w.points=edited erase p v.points ∧ t.reg 0=.ptr r ∧
      t.heap.keys\names w a=s.heap.keys\names v a ∧ (∀i∈s.heap.keys,i∉names v a → t.heap.lookup i=s.heap.lookup i) ∧
      (∀row,s.heap.lookup a=some row → t.heap.lookup a=some (published row w (nextHistory erase n w.points.card))) ∧
      k+w.credit≤v.credit+epochPrice erase v.points.card+30 := by
  obtain ⟨b,w,k,run,state,points,root,keys,kept,header,paid⟩ := edit_runs s rep erase p ok ptr x y
  cases erase with
  | false => exact ⟨b,w,k,run,state,points,root,keys,kept,header,by simpa [epochPrice] using paid⟩
  | true =>
    obtain ⟨t,final_,new_,addr,same,rows,hdr⟩ := census_runs state root
    have all_ := Routine.seq_runs 6 run final_
    have smaller : w.points.card≤v.points.card := points ▸ Finset.card_erase_le
    refine ⟨t,w,k+1+(19+3*w.points.card),all_.mono le_rfl (max_le le_rfl run.output_size),new_,points,addr,?_,?_,?_,?_⟩
    · rw [same];exact keys
    · intro i live miss
      exact (rows i (fun eq => miss (eq ▸ Finset.mem_insert_self ..))).trans (kept i live miss)
    · intro row rd
      have h := hdr _ (header _ rd)
      simpa only [nextHistory,ite_true,age,published,Function.update_idem] using h
    · simp only [epochPrice,ite_true];omega

end DCH.Parametric.SecondaryHeader
