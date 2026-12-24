module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkPlan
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

open Bands (pin slot)
open Cuts (lanePort dest withCuts)
namespace Mark

def run (b : Bool) := Bands.call (lift routine) (lanePort b) (dest b)
def both : Bands.Code := .seq (pin 8) (run false) (run true)

variable {s t : Bank} {vs : List Loc} {cs : List Cut} {ws : Writes}
  {b : Bool} {h : Heap} {x : Data}

theorem run_one (tr : Trace false vs cs ws)
    (tags : Tags s.heap vs cs) (src : path s.heap vs) (rows : track s.heap cs)
    (head : slot s (lanePort b) = first vs) (cut : slot s (dest b) = frontCut cs) :
    ∃ t, (run b).Runs s t (42*vs.length+5+4) s.size ∧
      t.heap = applyWrites s.heap ws ∧ ∀ j, slot t j = slot s j := by
  apply Bands.call_runs (Post:=fun m => m.heap = applyWrites s.heap ws) le_rfl
  intro y hp l r
  obtain ⟨z,go,e⟩ := routine_runs tr (by rw [hp];exact tags) (by rw [hp];exact src) (by rw [hp];exact rows)
    (l.trans head) (r.trans cut)
  have eq : y.size = s.size := by rw [Store.size,hp];rfl
  rw [eq] at go
  exact ⟨_,bank go,by rw [e,hp]⟩

theorem path_after (ws : Writes) (p : path h vs) : path (applyWrites h ws) vs := by
  induction ws generalizing h with
  | nil => exact p
  | cons w ws ih => exact ih (path_edit p)

theorem track_after (ws : Writes) (p : track h cs) : track (applyWrites h ws) cs := by
  induction ws generalizing h with
  | nil => exact p
  | cons w ws ih => exact ih (track_edit p)

theorem track_from {xs : List Cut} (a : Lane x h b) (eq : x.cuts b = xs++cs) :
    track h cs := by
  induction cs generalizing xs with
  | nil => trivial
  | cons c cs ih =>
    have len : xs.length < (x.cuts b).length := by simp [eq]
    have at_ : (x.cuts b)[xs.length] = c := by simp [eq]
    have n : next ((x.cuts b).map Cut.addr) xs.length = frontCut cs := by
      simp only [eq,List.map_append,List.map_cons,next,List.getElem?_append_right
        (show (xs.map Cut.addr).length ≤ xs.length+1 by simp),List.length_map]
      cases cs <;> simp [frontCut,front,optPtr]
    obtain ⟨_,_,lk⟩ := a.cut xs.length len
    rw [at_,n] at lk
    exact ⟨⟨_,lk,rfl,rfl,rfl⟩,ih (xs:=xs++[c]) (by simp [eq])⟩

theorem Tags.after (ws : Writes) (a : Tags h vs cs) : Tags (applyWrites h ws) vs cs := by
  induction ws generalizing h with
  | nil => exact a
  | cons w ws ih => exact ih (a.move fun lk => edit lk)

theorem Tags.of_lane (a : Lane x h b) : Tags h (x.lane b) (x.cuts b) := by
  constructor
  · intro v m
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    exact (cache_compatible (a.cells i hi).2.2.1).2.1
  intro c m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨Cut.tagged (a.cut i hi).1,Cut.tagged (a.cut i hi).2.1⟩

theorem run_both {l r : Writes} (lanes : ∀ b, Lane x s.heap b)
    (heads : Heads (small s) x)
    (left : Trace false (x.lane false) (x.cuts false) l)
    (right : Trace false (x.lane true) (x.cuts true) r) :
    ∃ t, both.Runs s t (42*x.all.length+19) s.size ∧
      t.heap = applyWrites (applyWrites s.heap l) r ∧ Heads (small t) x := by
  have src (b) := path_of (Cuts.path_from (xs:=[]) (lanes b) rfl)
  have tr (b) := track_from (xs:=[]) (lanes b) rfl
  obtain ⟨y,one,hp,k⟩ := run_one (s:=s) (b:=false) left (Tags.of_lane (lanes _)) (src _) (tr _) (heads 0) (heads 6)
  obtain ⟨t,two,e,keep⟩ := run_one (s:=y) (b:=true) right
    (by rw [hp];exact (Tags.of_lane (lanes _)).after _)
    (by rw [hp];exact path_after _ (src _)) (by rw [hp];exact track_after _ (tr _))
    ((k 1).trans (heads 1)) ((k 7).trans (heads 7))
  have sz := one.output_size
  refine ⟨_,(Routine.seq_runs _ one two).mono
    (by rw [Data.all,List.length_append];omega) (max_le le_rfl sz),by rw [e,hp],?_⟩
  intro i
  exact (keep ⟨i.val,by omega⟩).trans ((k ⟨i.val,by omega⟩).trans (heads i))

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
