module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.DirectRay
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WindowCursors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Direct
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open PerturbCmp SymbolicApply DisjointCoreTwoPhase.Scan
open scoped Classical

variable {x : Data} {b : Bool} {f h : Heap} {pre mid post : List Loc} {u v : Loc}

/-- A bracket is witnessed by a contiguous sublist of the original lane.
Its width counts links, so both exclusive scans have this length. -/
def Bracket (x : Data) (b : Bool) (l r : Word) (width : ℕ) :=
  ∃ (pre mid post : List Loc) (u v : Loc), x.lane b = pre ++ u :: (mid ++ v :: post) ∧
    l = .ptr u.addr ∧ r = .ptr v.addr ∧ width = mid.length + 1

theorem Bracket.paths {l r n} (a : Bracket x b l r n) (live : Live x f b) :
    ∃ ls rs, Cursors f l r ls rs ∧ ls.length = n ∧ rs.length = n := by
  obtain ⟨_,_,_,_,_,eq,rfl,rfl,rfl⟩ := a
  exact ⟨_,_,cursors live eq,by simp [points],by simp [points]⟩

theorem narrow_forward (live : Live x h b) (ray : SymShortcut) (prev : Word)
    (eq : x.lane b = pre ++ u :: (mid ++ v :: post)) :
    let vs := points x b false (u::mid)
    Bracket x b (lastAt h false ray vs (.ptr u.addr) prev) (.ptr v.addr)
      ((rest ray vs).length + 1) := by
  induction mid generalizing u pre prev with
  | nil =>
    simp only [points,List.map_cons,List.map_nil,lastAt,rest]
    split <;> exact ⟨pre,[],post,u,v,eq,rfl,rfl,rfl⟩
  | cons a mid ih =>
    obtain ⟨row,lk,n,_⟩ := live.row eq
    simp only [points,List.map_cons,lastAt,rest]
    split
    · have next : field h u.addr (link false) = .ptr a.addr := by
        rw [field,lk]; exact n
      rw [next]
      exact ih (u:=a) (pre:=pre++[u]) _ (by simpa using eq)
    exact ⟨pre,a::mid,post,u,v,eq,rfl,rfl,by simp⟩

theorem narrow_backward (live : Live x h b) (ray : SymShortcut) (prev : Word)
    (eq : x.lane b = pre ++ u :: (mid ++ v :: post)) :
    let vs := (points x b true (mid ++ [v])).reverse
    Bracket x b (.ptr u.addr) (lastAt h true ray vs (.ptr v.addr) prev)
      ((rest ray vs).length + 1) := by
  induction mid using List.reverseRecOn generalizing v post prev with
  | nil =>
    simp only [points,List.nil_append,List.map_singleton,List.reverse_singleton,lastAt,rest]
    split <;> exact ⟨pre,[],post,u,v,eq,rfl,rfl,rfl⟩
  | append_singleton mid a ih =>
    have e : x.lane b = ((pre ++ u::mid) ++ [a]) ++ v :: post := by simpa using eq
    obtain ⟨row,lk,_,_,p,_⟩ := live.row e
    simp only [points,List.map_append,List.map_singleton,List.reverse_append,
      List.reverse_singleton,List.singleton_append,lastAt,rest]
    split
    · have prior : field h v.addr (link true) = .ptr a.addr := by
        rw [field,lk]
        have key : last ((pre ++ u::mid) ++ [a]) = .ptr a.addr := by
          simp only [last,List.map_append,List.map_singleton,List.getLast?_append,
            List.getLast?_singleton,Option.some_or]; rfl
        exact p.trans key
      rw [prior]
      have rec_ := ih (v:=a) (post:=v::post) (.ptr v.addr) (by simpa using eq)
      simpa only [points,List.map_append,List.map_singleton,List.reverse_append,
        List.reverse_singleton,List.singleton_append,rest] using rec_
    exact ⟨pre,mid++[a],post,u,v,eq,rfl,rfl,by simp⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Direct
