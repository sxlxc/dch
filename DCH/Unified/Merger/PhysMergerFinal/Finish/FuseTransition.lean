module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSweep
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseTracking
import Mathlib.Tactic

/-! A run begins at each transition of the historical marks. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


/-- The current cursor and the next point can both be covered, provided
that these two marks refer to different cuts. -/
def Boundary (l v : Loc) : Prop := ∀ i, v.shortcut = some i → l.shortcut ≠ some i

theorem first_clear (a : State x root h) (pos : x.lane d = pre ++ l::v::tail)
    (edge : Boundary l v) : ¬Deep x v.addr := by
  intro deep_
  obtain ⟨b,xs,p,w,q,ys,eq,e,_,mark,_,same,_⟩ := deep_
  have mw : w ∈ x.lane b := by simp [eq]
  obtain ⟨mem,side⟩ := a.mem_marked (d:=d) (vs:=[v]) mw (by simp [pos])
    (List.mem_map.mpr ⟨_,List.mem_cons_self,e.symm⟩)
  subst b
  have eq' : w = v := List.mem_singleton.mp mem
  subst w
  have sameSlot := (unique_slot (d:=d) (v:=v) (pre:=pre++[l]) (tail:=tail)
    (xs:=xs++[p]) (ys:=q::ys) a (by simp [pos]) (by simp [eq])).1
  have west : l = p := Option.some.inj (by simpa using congrArg List.getLast? sameSlot)
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp mark
  exact edge i hi ((congrArg Loc.shortcut west).trans (same.trans hi))

theorem entry (fr : Frame x h root d past gone cs g)
    (pos : x.lane d = pre ++ l::v::tail) (edge : Boundary l v)
    (inc : past ⊆ pre++[l]) :
    (∃ row, g.lookup v.addr = some row ∧ row 7 = optPtr v.shortcut) ∧ v ∉ past := by
  have eq : x.lane d = (pre++[l]) ++ v::tail := by simp [pos]
  have nd := (fr.state.lanes d).unique
  rw [eq,List.map_append] at nd
  have off : v.addr ∉ past.map Loc.addr := by
    intro hit
    obtain ⟨_,m,e⟩ := List.mem_map.mp hit
    exact (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem (inc m)) _
      (List.mem_map_of_mem List.mem_cons_self) e
  have mem : v ∈ x.lane d := by simp [pos]
  obtain ⟨_,rd,_,_,_,cut⟩ := line fr.state eq
  exact ⟨⟨_,(fr.exposed mem (first_clear fr.state pos edge) off).trans rd,cut⟩,
    fun m => off (List.mem_map_of_mem m)⟩

theorem split_marked (lane : x.lane d = pre ++ l::(v::vs ++ tail))
    (west : Boundary l v) (east : r.shortcut = none)
    (end_ : (v::vs).getLast? = some r)
    (m : v.shortcut = some c.addr) (br : Bracket (x.lane d) c a z) :
    l = a ∧ ∃ mid rest, vs = mid ++ z::rest ∧ ∀ w ∈ mid, w.shortcut = some c.addr := by
  obtain ⟨τ,ord,run⟩ := br.run.exists
  rw [lane,List.pairwise_append,List.pairwise_cons,List.cons_append,List.pairwise_cons] at ord
  have marked := (run v (by simp [lane])).mp m
  have left : l = a := by
    have ml := br.left
    rw [lane,List.cons_append] at ml
    rcases List.mem_append.mp ml with early | ml
    · have lt := ord.2.2 _ early _ List.mem_cons_self
      have lt' := ord.2.1.1 v (by simp)
      have cut := (run l (by simp [lane])).mpr ⟨lt,lt'.trans marked.2⟩
      exact (west _ m cut).elim
    rcases List.mem_cons.mp ml with eq|ml
    · exact eq.symm
    rcases List.mem_cons.mp ml with eq|ml
    · subst a;exact (lt_irrefl _ marked.1).elim
    exact (marked.1.not_ge (ord.2.1.2.1 _ ml).le).elim
  have rz : z ∈ vs ++ tail := by
    have mz := br.right
    rw [lane,List.cons_append] at mz
    rcases List.mem_append.mp mz with early|mz
    · exact (marked.2.not_ge (ord.2.2 _ early v (by simp)).le).elim
    rcases List.mem_cons.mp mz with eq|mz
    · subst z;exact (marked.2.not_ge (ord.2.1.1 v (by simp)).le).elim
    rcases List.mem_cons.mp mz with eq|mz
    · subst z;exact (lt_irrefl _ marked.2).elim
    exact mz
  have mz : z ∈ vs := by
    rcases List.mem_append.mp rz with early|late
    · exact early
    have mr := List.mem_of_getLast? end_
    have after : r ∈ vs := (List.mem_cons.mp mr).resolve_left (by
      rintro rfl
      cases east.symm.trans m)
    have inside := ord.2.1.2.1 r (List.mem_append_left _ after)
    have before_ := (List.pairwise_append.mp ord.2.1.2.2).2.2 r after z late
    have cut := (run r (by simp [lane,after])).mpr ⟨marked.1.trans inside,before_⟩
    cases east.symm.trans cut
  obtain ⟨mid,rest,eq⟩ := List.append_of_mem mz
  refine ⟨left,mid,rest,eq,?_⟩
  intro w mw
  have mw' : w ∈ vs := by simp [eq,mw]
  have after := ord.2.1.2.1 _ (List.mem_append_left _ mw')
  have before_ := (List.pairwise_append.mp ord.2.1.2.2).1
  rw [eq,List.pairwise_append] at before_
  exact (run w (by simp [lane,mw'])).mpr
    ⟨marked.1.trans after,before_.2.2 w mw z List.mem_cons_self⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
