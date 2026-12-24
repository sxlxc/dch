module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinSurvey
import Mathlib.Tactic

/-! Walk the clipped lane in either direction from any old cursor, including a deep pivot. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinUndo
open PinCourse DisjointCoreBack.Hull
open FingerTree24Mut (Step)
open CertRefine.Seed (Contains)
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}


variable {s g : Heap} {east : Bool} {next_ : Word}


theorem Path.cons (m : Path h east raw) (lk : Field h v.addr 2 (.ptr v.cache))
    (ptr : Advance h east v (Ends.first raw)) : Path h east (v::raw) := by
  rintro (_|⟨u,l⟩) w tail p
  · simp at p
    obtain ⟨rfl,rfl⟩ := p
    exact ⟨lk,ptr⟩
  exact m _ _ _ (List.cons.inj p).2

theorem Path.tail (m : Path h east (v::raw)) : Path h east raw := by
  intro l w tail p
  exact m (v::l) _ _ (by simp [p])

theorem Links.suffix (l : Links x d h) (p : x.lane d = pre ++ raw) :
    Path h true (raw.filter (visible x)) := by
  induction raw generalizing pre with
  | nil => intro _ _ _ m; simp at m
  | cons v raw ih =>
    have go := ih (pre:=pre++[v]) (by simpa using p)
    rw [List.filter_cons]
    split
    · exact go.cons (l.loc _ _ _ p).2.1 (l.forward p (.inl (of_decide_eq_true (by assumption))))
    exact go

theorem Links.prefixRev (l : Links x d h) (p : x.lane d = pre ++ raw) :
    Path h false (pre.filter (visible x)).reverse := by
  induction pre using List.reverseRecOn generalizing raw with
  | nil => intro _ _ _ m; simp at m
  | append_singleton pre v ih =>
    have eq : x.lane d = pre ++ v::raw := by simpa using p
    have go := ih eq
    rw [List.filter_append,List.filter_cons,List.filter_nil]
    split
    · rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
      exact go.cons (l.loc _ _ _ eq).2.1 (l.west eq (.inl (of_decide_eq_true (by assumption))))
    rwa [List.append_nil]

theorem Links.start (l : Links x d h) (p : x.lane d = pre ++ v::raw)
    (safe : ¬scalarTag h v.addr) :
    Path h true (v::raw.filter (visible x)) := by
  have go := l.suffix (pre:=pre++[v]) (raw:=raw) (by simpa using p)
  exact go.cons (l.loc _ _ _ p).2.1 (l.forward p (.inr safe))

theorem Links.extend (l : Links x d h) (inc : Contains h g) : Links x d g := by
  have keep {i j q} (m : Field h i j q) : Field g i j q :=
    let ⟨_,rd,e⟩ := m
    ⟨_,inc _ _ rd,e⟩
  refine ⟨⟨l.toSortedLane,l.addresses,fun _ m => keep (l.cache _ m),?_,?_⟩,?_,
    fun _ _ _ p => keep (l.back _ _ _ p)⟩
  · intro l' w t p
    obtain ⟨a,b,c⟩ := l.loc _ _ _ p
    exact ⟨keep a,keep b,c.imp keep (fun ⟨m,n⟩ => ⟨keep m,n⟩)⟩
  · intro c m
    obtain ⟨a,b,br,lk⟩ := l.exits _ m
    exact ⟨a,b,br,keep lk⟩
  intro c m
  obtain ⟨a,b,br,lk⟩ := l.endLeft _ m
  exact ⟨a,b,br,keep lk⟩

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
