module
public import DCH.Unified.Merger.DisjointCore.IncidentLane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore IncidentLane
open TieBookWrapper (Heap Row Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

namespace IndexLane

def head (vs : List Loc) := front (vs.map Loc.addr)

def Vacant (h : Heap) : Word → List Loc → Prop
  | _,[] => True
  | p,v::vs => (∃ r, h.lookup v.addr = some r ∧ r 1 = head vs ∧ r 3 = p ∧
      r 6 = .nil ∧ r 7 = optPtr v.shortcut) ∧ Vacant h (.ptr v.addr) vs

variable {s : Mem} {h g : Heap} {p : Word} {vs : List Loc} {xs : List (Loc × IncidentRec)}

theorem Vacant.move (a : Vacant h p vs)
    (frame : ∀ v ∈ vs, g.lookup v.addr = h.lookup v.addr) : Vacant g p vs := by
  induction vs generalizing p with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨r,lk,k⟩,tail⟩ := a
    exact ⟨⟨r,(frame _ List.mem_cons_self).trans lk,k⟩,
      ih tail (fun u m => frame u (List.mem_cons_of_mem _ m))⟩

def advance : Micro := .seq (.copy 0 4) (.read 0 1 0)
def step : Micro := .seq allocIncident advance
def allocate := repeatWhileNeq 0 8 8 (step.toRoutine 8)

/-- The prefix is already allocated. Exactly one new row is installed
per remaining locator. Port four ends at the last locator of the lane. -/
theorem allocate_runs (pre : Book h s.heap (s.reg 4) xs) (a : Vacant s.heap (s.reg 4) vs)
    (unique : (vs.map Loc.addr).Nodup) (cur : s.reg 0 = head vs) (nil : s.reg 8 = .nil) :
    ∃ t ys, allocate.Runs s t (9*vs.length+1) (s.size+vs.length) ∧
      Book h t.heap (t.reg 4) (ys++xs) ∧ ys.map Prod.fst = vs.reverse ∧
      (∀ z ∈ ys, z.2 = IncidentRec.blank z.2.addr) ∧ t.reg 8 = .nil := by
  induction vs generalizing s xs with
  | nil => exact ⟨_,[],whileNeq_done (cur.trans nil.symm),pre,rfl,by simp,nil⟩
  | cons v vs ih =>
    obtain ⟨⟨r,lk,next_,prev_,empty,cut⟩,tail⟩ := a
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp unique
    change s.reg 0 = .ptr v.addr at cur
    obtain ⟨y,i,go,fr,_,top,keep,heap⟩ := allocIncident_runs cur lk cut
    have diff : v.addr ≠ i := fun e => fr (e ▸ Finmap.mem_of_lookup_eq_some lk)
    let z := (y.put 4 (y.reg 0)).put 0 (head vs)
    have read : y.heap.lookup v.addr = some (Function.update r 6 (.ptr i)) := by
      rw [heap,Finmap.lookup_insert_of_ne _ diff,Finmap.lookup_insert]
    have ev : advance.exec y = some z := by
      simp +decide [advance,Step.exec,z,Store.put,top,cur,read,next_]
    have run : (step.toRoutine 8).Runs s z 7 (s.size+1) :=
      (Routine.seq_runs 8 go (Step.sound _ _ ev).1).mono le_rfl (max_le le_rfl go.output_size)
    have bk : Book h z.heap (z.reg 4) ((v,.blank i)::xs) := by
      change Book h y.heap (y.reg 0) _
      rw [heap,top,cur]
      exact Book.cons (v:=v) (u:=.blank i) (by rw [prev_];exact pre) lk empty fr
    have vacant : Vacant z.heap (z.reg 4) vs := by
      change Vacant y.heap (y.reg 0) vs
      rw [top,cur]
      apply tail.move
      intro u m
      have off : u.addr ≠ v.addr := fun e => ne (e ▸ List.mem_map_of_mem (f:=Loc.addr) m)
      have live {w : Word} {us : List Loc} (ok : Vacant s.heap w us) (mem : u ∈ us) :
          u.addr ∈ s.heap := by
        induction us generalizing w with
        | nil => contradiction
        | cons j js more =>
          rcases List.mem_cons.mp mem with rfl|n
          · obtain ⟨_,rd,_⟩ := ok.1;exact Finmap.mem_of_lookup_eq_some rd
          exact more ok.2 n
      rw [heap,Finmap.lookup_insert_of_ne _ (show u.addr ≠ i from fun e => fr (e ▸ live tail m)),
        Finmap.lookup_insert_of_ne _ off]
    obtain ⟨t,ys,steps,out,order,blank,save⟩ := ih bk vacant nd rfl (keep.trans nil)
    have sz := run.output_size
    refine ⟨t,ys++[(v,.blank i)],(whileNeq_step (by simp [cur,nil]) run steps).mono
      (by simp only [List.length_cons];omega) (by simp only [List.length_cons];omega),
      by simpa using out,by simp [order],?_,save⟩
    simp only [List.mem_append,List.mem_singleton]
    rintro w (m|rfl)
    · exact blank _ m
    rfl

end IndexLane
end DCH.Unified.Merger.DisjointCoreCreate
