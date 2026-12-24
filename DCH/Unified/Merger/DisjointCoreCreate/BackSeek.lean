module
public import DCH.Unified.Merger.DisjointCoreCreate.BackTest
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

open SymbolicCreate Payload
namespace Back

inductive Reaches (h : Heap) (v : Loc) : Word → ℕ → Prop
  | hit {w} (p : Source h v w) : Reaches h v (.ptr v.addr) 0
  | skip {w u n} (p : Source h u w) (ne : u.point ≠ v.point)
      (back : Reaches h v w n) : Reaches h v (.ptr u.addr) (n+1)

variable {h : Heap} {v : Loc} {x : Data} {b : Bool} {xs ys zs : List Loc}
  {s : Mem} {a n : ℕ} {w : Word}

theorem walk (lane_ : Lane x h b) (nd : ((x.lane b).map Loc.point).Nodup)
    (eq : x.lane b = (xs++[v]++ys)++zs) :
    Reaches h v (last (xs++[v]++ys)) ys.length := by
  induction ys using List.reverseRecOn generalizing zs with
  | nil =>
    have src := source_at (xs:=xs) (ys:=zs) (v:=v) lane_ (by simpa using eq)
    simp only [List.length_nil,List.append_nil,last,List.map_append,List.map_singleton,
      List.getLast?_concat,optPtr]
    exact .hit src
  | append_singleton ys u ih =>
    have cut : x.lane b = (xs++[v]++ys)++u::zs := by simpa using eq
    have src := source_at lane_ cut
    rw [cut,List.map_append,List.map_cons,List.nodup_append] at nd
    have ne : u.point ≠ v.point := fun e => nd.2.2 _
      (List.mem_map_of_mem (f:=Loc.point) (show v ∈ xs++[v]++ys by simp)) _ List.mem_cons_self e.symm
    rw [← List.append_assoc,List.length_append,List.length_singleton,
      show last (xs++[v]++ys++[u]) = .ptr u.addr by rw [last,List.map_append,List.map_singleton,List.getLast?_concat];rfl]
    exact .skip src ne (ih cut)

theorem seek_runs (src : Reaches s.heap v (s.reg 0) n)
    (ptr : s.reg 5 = .ptr a) (row : TaggedPointRow s.heap a v.point)
    (nil : s.reg 4 = .nil) (live : s.reg 6 ≠ s.reg 4) :
    ∃ t, seek.Runs s t (28*(n+1)+1) s.size ∧ Fixed s t ∧ t.reg 8 = .ptr v.addr := by
  generalize hw : s.reg 0 = w at src
  generalize hp : s.heap = h at src
  induction src generalizing s with
  | hit p =>
    subst h
    obtain ⟨t,go,f,_,cur,_,end_⟩ := test_runs p hw ptr row
    have stop : t.reg 6 = t.reg 4 := by rw [end_,ite_eq_left rfl,f.keep 4 (by decide) (by decide),nil]
    have done_ : seek.Runs t t 1 t.size := whileNeq_done stop
    exact ⟨_,(whileNeq_step live go done_).mono le_rfl (by simp [f.size]),f,cur⟩
  | skip p ne _ ih =>
    subst h
    obtain ⟨t,go,f,n,_,_,more⟩ := test_runs p hw ptr row
    have z := f.keep 4 (by decide) (by decide)
    obtain ⟨u,run,g,post⟩ := ih (s:=t) ((f.keep 5 (by decide) (by decide)).trans ptr)
      (by rw [f.heap];exact row) (z.trans nil) (by rw [more,ite_eq_right ne,z];exact live) n f.heap
    exact ⟨_,(whileNeq_step live go run).mono (by omega) (by simp [f.size]),f.trans g,post⟩

end Back
end DCH.Unified.Merger.DisjointCoreCreate
