module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseFrame
import Mathlib.Tactic

/-! A chunk extracted from the ordered lane is executable on the
compressed heap, including removal in the middle of the cut list. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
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


theorem Frame.before (fr : Frame x h root d past gone cs g)
    (pos : x.lane d = pre ++ v::tail) :
    ∃ row, g.lookup v.addr = some row ∧ row 3 = optPtr (pre.map Loc.addr).getLast? := by
  obtain ⟨_,rd,_,_,before_,_⟩ := line fr.state pos
  exact ⟨_,fr.read (by simp [pos]) rd,(compress_other (by decide)).trans before_⟩

theorem Frame.next (fr : Frame x h root d past gone cs g)
    (pos : x.lane d = pre ++ v::a::tail) :
    ∃ row, g.lookup v.addr = some row ∧ row 1 = .ptr a.addr := by
  obtain ⟨_,rd,_,after_,_⟩ := line fr.state pos
  exact ⟨_,fr.read (by simp [pos]) rd,(compress_other (by decide)).trans after_⟩

theorem Frame.live (fr : Frame x h root d past gone cs g) (m : v ∈ x.lane d) :
    v.addr ∈ g := by
  obtain ⟨_,_,pos⟩ := List.append_of_mem m
  obtain ⟨_,rd,_⟩ := fr.before pos
  exact Finmap.mem_of_lookup_eq_some rd

theorem Frame.head (fr : Frame x h root d past gone cs g)
    (pos : x.lane d = pre ++ l::v::tail) (left : l.shortcut = none)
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
  exact ⟨⟨_,(fr.exposed mem (next_free fr.state pos left) off).trans rd,cut⟩,
    fun m => off (List.mem_map_of_mem m)⟩

theorem Frame.land (fr : Frame x h root d past gone cs g)
    (pos : x.lane d = pre ++ l::(mid ++ r::tail))
    (inc : past ⊆ pre++[l]) (p : SpineFront.PinnedRow g c l r)
    (last : mid.getLast? = some z) :
    (∃ row, g.lookup c.addr = some row ∧ row 9 = .ptr r.cache) ∧
    (∃ row, g.lookup r.cache = some row ∧ row 6 = .ptr r.addr) ∧
    ∃ row, g.lookup r.addr = some row ∧ row 3 = .ptr z.addr := by
  have sub : past ⊆ x.lane d := by
    intro v m
    have hit := inc m
    simp [pos] at hit ⊢;tauto
  have mr : r ∈ x.lane d := by simp [pos]
  obtain ⟨_,rd,_,_,_,key⟩ := p.2
  obtain ⟨_,lk,back⟩ := (_root_.DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.cache fr.state mr).1
  obtain ⟨_,link,before_⟩ := fr.before (pre:=(pre++[l])++mid) (v:=r) (tail:=tail) (by simp [pos])
  refine ⟨⟨_,rd,key⟩,⟨_,(fr.cache sub mr).trans lk,back⟩,_,link,before_.trans ?_⟩
  rw [List.getLast?_map,List.getLast?_append,last];rfl

theorem Frame.jump (fr : Frame x h root d past gone (left ++ c::right) g)
    (lane : x.lane d = pre ++ l::(mid ++ r::tail))
    (inc : past ⊆ pre++[l]) (p : SpineFront.PinnedRow h c l r)
    (first : mid.head? = some y) (last : mid.getLast? = some z) :
    Jump g root d c (left.map Cut.addr).getLast? (right.map Cut.addr).head? y z r := by
  have pins := fr.deck.pins c (by simp) _ _ p
  obtain ⟨pin,cache,back⟩ := fr.land lane inc pins last
  have live (v) (m : v ∈ mid) : v.addr ∈ CutList.drop g root d left c right := by
    have mv : v ∈ x.lane d := by simp [lane,m]
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (fr.live mv)
    have off : v.addr ∉ root :: (left ++ c::right).flatMap Cut.ids :=
      fun hit => (off_addr fr.state mv).1 (sub_deck fr.sub hit)
    exact Finmap.mem_of_lookup_eq_some ((away off).trans rd)
  exact ⟨fr.deck.toLinks.remove pins,pin,cache,back,
    live _ (List.mem_of_head? first),live _ (List.mem_of_getLast? last)⟩

theorem Frame.one {del : Option Cut} (fr : Frame x h root d past gone cs g)
    (lane : x.lane d = pre ++ l::(mid ++ r::tail)) (inc : past ⊆ pre++[l])
    (step : Chunk x h d l mid r del) :
    ∃ f keep, Hop g root d l r f del ∧ Frame x h root d (past++mid) (gone++del.toList) keep f := by
  obtain ⟨west,_,block⟩ := step
  cases del with
  | none =>
    change mid = [] at block
    subst mid
    change x.lane d = pre ++ l::r::tail at lane
    obtain ⟨⟨_,rd,mark⟩,_⟩ := fr.head lane west inc
    refine ⟨_,cs,.edge r (fr.next lane) ⟨_,rd,?_⟩,?_⟩
    · rw [mark,‹r.shortcut = none›];rfl
    simpa using fr
  | some c =>
    obtain ⟨mc,pin,br,ne,marks⟩ := block
    let y := mid.head ne
    have first : mid.head? = some y := List.head?_eq_some_head ne
    let z := mid.getLast ne
    have last : mid.getLast? = some z := List.getLast?_eq_some_getLast ne
    obtain ⟨ys,eq⟩ := List.head?_eq_some_iff.mp first
    have pos : x.lane d = pre ++ l::y::(ys++r::tail) := by simp [lane,eq]
    obtain ⟨⟨_,rd,m⟩,fresh⟩ := fr.head pos west inc
    have my := List.mem_of_head? first
    have here := fr.pending mc (by simp [lane,my]) (marks _ my) fresh
    obtain ⟨left,right,rfl⟩ := List.append_of_mem here
    refine ⟨_,_,.jump r y z c _ _ (fr.next pos) ⟨_,rd,?_⟩ (fr.jump lane inc pin first last),
      fr.splice lane br marks first last⟩
    rw [m,marks y my];rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
