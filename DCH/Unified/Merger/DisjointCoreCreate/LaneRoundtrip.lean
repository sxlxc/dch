module
public import DCH.Unified.Merger.DisjointCoreCreate.AllocateLane
public import DCH.Unified.Merger.DisjointCoreCreate.PayloadPath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate.IndexLane
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore IncidentLane
open TieBookWrapper (Heap Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {h : Heap} {b : Bool} {xs vs : List Loc}

theorem vacant_lane (lane : Lane x h b) (clean : ∀ v ∈ x.lane b, v.incident = none)
    (eq : x.lane b = xs ++ vs) : Vacant h (Payload.last xs) vs := by
  induction vs generalizing xs with
  | nil => trivial
  | cons v vs ih =>
    have len : xs.length < (x.lane b).length := by simp [eq]
    have at_ : (x.lane b)[xs.length] = v := by simp [eq]
    have prev_ : prev ((x.lane b).map Loc.addr) xs.length = Payload.last xs := by
      rw [eq,List.map_append,prev,Payload.last,List.take_left' (by simp)]
    have next_ : next ((x.lane b).map Loc.addr) xs.length = head vs := by
      rw [eq,List.map_append,next,head,front,List.getElem?_append_right (by simp)]
      simp [List.head?_eq_getElem?]
    obtain ⟨_,_,_,_,_,_,lk⟩ := lane.cells _ len
    rw [at_] at lk
    have vacant := clean v (by simp [eq])
    have tail := ih (xs:=xs++[v]) (by simp [eq])
    rw [show Payload.last (xs++[v]) = .ptr v.addr by simp [Payload.last,optPtr]] at tail
    exact ⟨⟨_,lk,next_,prev_,by simp [locRow,vacant,optPtr],rfl⟩,tail⟩

def rewind : Micro := .copy 4 0
def roundtrip := Routine.seq 8 allocate (.seq 8 (rewind.toRoutine 8) IncidentLane.release)

/-- The original lane, caches and all framed rows are recovered exactly. -/
theorem roundtrip_runs (a : Assembled x s.heap) (clean : ∀ v ∈ x.lane b, v.incident = none)
    (cur : s.reg 0 = head (x.lane b)) (empty : s.reg 4 = .nil) (nil : s.reg 8 = .nil) :
    ∃ t, roundtrip.Runs s t (20*(x.lane b).length+5) (s.size+(x.lane b).length) ∧
      t.heap = s.heap := by
  have sub : (x.lane b).Sublist x.all := by
    cases b
    · exact List.sublist_append_left ..
    exact List.sublist_append_right ..
  have nd := (sub.map Loc.addr).nodup (Relabel.apart a).1
  have ready : Vacant s.heap (s.reg 4) (x.lane b) := by
    rw [empty];exact vacant_lane (a.lanes b) clean (xs:=[]) rfl
  obtain ⟨y,ys,one,book,order,_,keep⟩ := allocate_runs
    (h:=s.heap) (xs:=[]) (by rw [empty];exact .nil) ready nd cur nil
  let u := y.put 0 (y.reg 4)
  have two : (rewind.toRoutine 8).Runs y u 1 y.size := (Step.sound _ _ rfl).1
  obtain ⟨t,three,out⟩ := release_runs (s:=u) book rfl rfl keep
  have len := congrArg List.length order
  simp only [List.length_map,List.length_reverse] at len
  rw [List.append_nil] at three
  have sz := one.output_size
  have same : u.size = y.size := rfl
  exact ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two three)).mono (by omega) (by omega),out⟩

end DCH.Unified.Merger.DisjointCoreCreate.IndexLane
