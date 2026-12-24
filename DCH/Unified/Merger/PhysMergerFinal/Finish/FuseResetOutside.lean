module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetLabels
import Mathlib.Tactic

/-! A mark outside the replaced block keeps its enabled status, including the first mark after a block. -/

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


theorem AdjacentRun.Processed.split_owner (p : Processed x h root d us dst g t gone)
    (mu : a ∈ us) (mv : v ∈ x.lane d) (off : v ∉ us)
    (tag : v.shortcut ≠ none) : a.shortcut ≠ v.shortcut := by
  intro same
  obtain ⟨i,e⟩ := Option.ne_none_iff_exists'.mp tag
  rcases p.trace with ⟨rfl,_⟩|⟨cs,k,m,cut,_⟩
  · contradiction
  obtain ⟨_,fr,_⟩ := cut.trace
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (fr.covered _ mu i (same.trans e))
  exact off (fr.seen _ mc _ mv e)

theorem last_of_predecessor (st : Chord.State x root h)
    (span : x.lane d = pre ++ us ++ tail)
    (pos : x.lane d = xs ++ a::v::ys) (m : a ∈ us) (off : v ∉ us) :
    us.getLast? = some a := by
  obtain ⟨left,right,eq⟩ := List.append_of_mem m
  have l : x.lane d = (pre++left) ++ a::(right++tail) := by simp [span,eq]
  have same := (unique_slot st l pos).2
  cases right with
  | nil => simp [eq]
  | cons u vs =>
    obtain rfl : u = v := (List.cons.inj same).1
    exact (off (by simp [eq])).elim

theorem outside_iff {r : Relabeled x dst}
    (st : Chord.State x root h') (span : x.lane d = pre ++ us ++ tail)
    (old : Graph x root base) (new_ : Graph dst root f)
    (p : Processed x h root d us dst g t gone) (fixed : RepairedMarks x dst us r)
    (mv : v ∈ x.lane b) (off : v ∉ us) :
    Enabled dst (Relabel.loc r.tags v) ↔ Enabled x v := by
  let map := Relabel.loc r.tags
  have same := fixed.kept _ (mem_all mv) off
  obtain ⟨xs,ys,pos⟩ := List.append_of_mem mv
  have pos' : dst.lane b = xs.map map ++ map v::ys.map map := by
    rw [r.lane,pos,List.map_append,List.map_cons]
  rw [SpineCore.enabled_iff new_ pos',SpineCore.enabled_iff old pos,same]
  by_cases tag : v.shortcut = none
  · simp [tag]
  rw [or_iff_right tag,or_iff_right tag,List.getLast?_map]
  suffices ∀ u, xs.getLast? = some u →
      ((map u).shortcut ≠ v.shortcut ↔ u.shortcut ≠ v.shortcut) by
    constructor
    · rintro ⟨u,hit,diff⟩
      obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨a,e,(this a e).mp diff⟩
    rintro ⟨u,hit,diff⟩
    exact ⟨map u,by rw [hit];rfl,(this u hit).mpr diff⟩

  intro u hit
  have mu : u ∈ x.lane b := by rw [pos];exact List.mem_append_left _ (List.mem_of_getLast? hit)
  by_cases in_ : u ∈ us
  · have inc : us ⊆ x.lane d := fun _ m => by simp [span,m]
    have side := (st.mem_marked mu inc (List.mem_map_of_mem in_)).2
    subst b
    obtain ⟨left,eq⟩ := List.getLast?_eq_some_iff.mp hit
    have pair : x.lane d = left ++ u::v::ys := by simp [pos,eq]
    have stop := last_of_predecessor st span pair in_ off
    exact iff_of_true (fun e => tag (e.symm.trans (fixed.last _ stop)))
      (p.split_owner in_ mv off tag)
  rw [show (map u).shortcut = _ from fixed.kept _ (mem_all mu) in_]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
