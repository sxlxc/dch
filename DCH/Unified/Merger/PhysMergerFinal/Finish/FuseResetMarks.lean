module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineRun
import Mathlib.Tactic

/-! Determine the enabled vertices after a marked interval is replaced. -/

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

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open AdjacentRun
open SpineCore (Enabled)
variable {dst : Data} {us : List Loc} {job : Job}
  {tab : IncidentTable} {h' g' : Heap}


/-- The old and new lane entries coincide outside the splice. The last point
inside it is unmarked, and its only active points are exactly the anchors. -/
structure RepairedMarks (x dst : Data) (us : List Loc) (r : Relabeled x dst) : Prop where
  kept : ∀ v ∈ x.all, v ∉ us → (Relabel.loc r.tags v).shortcut = v.shortcut
  last : ∀ v ∈ us.getLast?, (Relabel.loc r.tags v).shortcut = none
  reset : ∀ v ∈ us, Enabled dst (Relabel.loc r.tags v) ↔ v ∈ anchors us

theorem address_out (st : Chord.State x root h) (inc : us ⊆ x.lane d)
    (m : v ∈ x.all) (off : v ∉ us) : v.addr ∉ us.map Loc.addr := by
  intro hit
  rcases List.mem_append.mp m with p|p <;> exact off (st.mem_marked p inc hit).1

theorem shortcut_wipe {lab : Relabeled x dst}
    (st : Chord.State x root h) (inc : us ⊆ x.lane d) (small : us.length ≤ 2)
    (eq : ∀ v, Relabel.loc lab.tags v = wipe us v) : RepairedMarks x dst us lab := by
  have clear (v) (m : v ∈ us) : (Relabel.loc lab.tags v).shortcut = none := by
    rw [eq]
    exact ite_eq_left (List.mem_map_of_mem m)
  refine ⟨?_,fun _ m => clear _ (List.mem_of_getLast? m),?_⟩
  · intro v mv off
    rw [eq]
    exact ite_eq_right (address_out st inc mv off)
  intro v mv
  rw [anchors,List.take_of_length_le small]
  exact iff_of_true (.inl (clear v mv)) (List.mem_append_left _ mv)

theorem large_reset (new_ : Chord.State dst root g)
    (lab : Relabeled x dst)
    (lane : x.lane d = pre ++ ((l::v::vs) ++ [r]) ++ tail)
    (bare : (Relabel.loc lab.tags l).shortcut = none)
    (far : (Relabel.loc lab.tags r).shortcut = none)
    (all : ∀ w ∈ v::vs, (Relabel.loc lab.tags w).shortcut = some i) :
    ∀ q ∈ (l::v::vs) ++ [r], Enabled dst (Relabel.loc lab.tags q) ↔
      q ∈ anchors ((l::v::vs) ++ [r]) := by
  let f := Relabel.loc lab.tags
  have move : dst.lane d = pre.map f ++ f l::f v::(vs.map f ++ f r::tail.map f) := by
    simp [lab.lane,lane,f]
  have side : (f v).side = d := by
    have m : f v ∈ dst.lane d := by simp [move]
    obtain ⟨_,lt,ew⟩ := List.mem_iff_getElem.mp m
    exact ew ▸ ((new_.lanes d).cells _ lt).1
  have second : Enabled dst (f v) := by
    refine .inr ⟨f l,?_,by rw [bare,all _ List.mem_cons_self];simp⟩
    rw [side]
    exact ⟨_,_,move⟩
  have first : Enabled dst (f l) := .inl bare
  have last : Enabled dst (f r) := .inl far
  intro q mq
  have ends : q ∈ anchors ((l::v::vs) ++ [r]) ↔ q = l ∨ q = v ∨ q = r := by
    rw [anchors,List.getLast?_concat];simp
  rw [ends]

  constructor
  · intro enabled
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mq
    rcases mq with (a|a|m)|a
    · exact .inl a
    · exact .inr (.inl a)
    · obtain ⟨left,right,split⟩ := List.append_of_mem m
      let p := (v::left).getLast (by simp)
      obtain ⟨init,cut⟩ := List.getLast?_eq_some_iff.mp
        (show (v::left).getLast? = some p from List.getLast?_eq_some_getLast _)
      have mp : p ∈ v::vs := List.cons_subset_cons v
        (show left ⊆ vs from by rw [split]; exact List.subset_append_left ..) (List.getLast_mem _)
      have loc : dst.lane d =
          ((pre++l::init).map f) ++ f p::f q::((right++r::tail).map f) := by
        calc
          _ = ((pre++[l])++(v::left)++q::(right++r::tail)).map f := by simp [move,split]
          _ = _ := by rw [cut];simp
      exact (disabled new_ loc (all _ mp) (all _ (List.mem_cons_of_mem _ m)) enabled).elim
    exact .inr (.inr a)
  rintro (rfl|rfl|rfl)
  · exact first
  · exact second
  exact last

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
