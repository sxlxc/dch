module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCleanRun
import Mathlib.Tactic

/-! A cleared replacement leaves every external pin enabled. Internal cache entries are all empty. -/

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


open SpineCore

theorem Model.cache_row (m : Model x (rinse h vs) root d l r vs gone cs k c g)
    (a : State x root h) (mv : v ∈ x.all) (rd : h.lookup v.cache = some row) :
    ∃ w, g.lookup v.cache = some w ∧
      w 8 = (if v.cache ∈ vs.map Loc.cache then .nil else row 8) := by
  have off : v.cache ∉ root :: (x.cuts d).flatMap Cut.ids := by
    rcases List.mem_append.mp mv with p|p <;> exact (off_addr a p).2.1
  obtain ⟨_,lk,_,last⟩ := rinse_read (vs:=vs) rd
  obtain ⟨_,out,fields⟩ := m.out.old ((m.removed.outside off).trans lk)
  exact ⟨_,out,(fields 8).trans (by simp [cutHeadField,last];split <;> simp)⟩

theorem outside_enabled (a : State x root h) (lane : x.lane d = span pre l vs r tail)
    (east : r.shortcut = none) (m : v ∈ x.all)
    (off : v.cache ∉ vs.map Loc.cache) (allowed : Enabled x v) :
    Enabled (result x d cs c vs) (paint c.addr vs v) := by
  have inc : vs ⊆ x.lane d := by intro v n;simp [lane,span,n]
  have out : v.addr ∉ vs.map Loc.addr := by
    intro hit
    have mv : v ∈ vs := by
      rcases List.mem_append.mp m with l|r
      · exact (a.mem_marked l inc hit).1
      exact (a.mem_marked r inc hit).1
    exact off (List.mem_map_of_mem mv)
  have retained : (paint c.addr vs v).shortcut = v.shortcut := ite_eq_right out
  by_cases clear : v.shortcut = none
  · exact .inl (retained.trans clear)
  obtain ⟨y,pair,diff⟩ := allowed.resolve_left clear
  have yp : y.addr ∉ vs.map Loc.addr := by
    intro hit
    obtain ⟨my,side⟩ := a.mem_marked pair.mem.1 inc hit
    rw [side] at pair
    obtain ⟨p,q,eq⟩ := List.append_of_mem my
    obtain ⟨a',b',cut⟩ := pair
    have at_ : x.lane d = ((pre++[l])++p) ++ y::(q++r::tail) := by simp [lane,span,eq]
    have same := (unique_slot a at_ cut).2
    cases q with
    | nil =>
      have e : r = v := (List.cons.inj same).1
      exact clear (e ▸ east)
    | cons z zs =>
      have e : z = v := (List.cons.inj same).1
      exact out (List.mem_map_of_mem (by simp [eq,e]))
  refine .inr ⟨paint c.addr vs y,?_,?_⟩
  · obtain ⟨a,b,e⟩ := pair
    refine ⟨a.map (paint c.addr vs),b.map (paint c.addr vs),?_⟩
    change (x.lane v.side).map (paint c.addr vs) = _
    rw [e,List.map_append,List.map_cons,List.map_cons]
  rw [retained]
  exact fun e => diff ((show (paint c.addr vs y).shortcut = _ from ite_eq_right yp).symm.trans e)

theorem Model.pin (m : Model x (rinse h vs) root d l r vs gone cs k c g)
    (a : State x root h) (lane : x.lane d = span pre l vs r tail)
    (east : r.shortcut = none) (mv : v ∈ x.all) (rd : g.lookup v.cache = some row)
    (ptr : row 8 ≠ .nil) :
    ∃ old, h.lookup v.cache = some old ∧ row 8 = old 8 ∧
      (Enabled x v → Enabled (result x d cs c vs) (paint c.addr vs v)) := by
  have old : ∃ r, h.lookup v.cache = some r := by
    rcases List.mem_append.mp mv with l|r
    · obtain ⟨_,lk,_⟩ := (cache a l).1
      exact ⟨_,lk⟩
    obtain ⟨_,lk,_⟩ := (cache a r).1
    exact ⟨_,lk⟩
  obtain ⟨_,lk⟩ := old
  obtain ⟨_,lk',eq⟩ := m.cache_row a mv lk
  cases Option.some.inj (lk'.symm.trans rd)
  split at eq
  · exact (ptr eq).elim
  exact ⟨_,lk,eq,outside_enabled a lane east mv (by assumption)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
