module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseReplace
import Mathlib.Tactic

/-! On replacing a span, the new scalar marks are the old deep marks
together with the strict interior of the open run of the new chord.
The entry and exit of this run carry the two new owner pointers. -/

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


def Dark (vs : List Loc) (v : Loc) := v.shortcut ≠ none ∨ v.addr ∈ vs.map Loc.addr
def Triple (x : Data) (j : ℕ) (vs : List Loc) (i : ℕ) :=
  ∃ d pre p v q tail, x.lane d = pre ++ p::v::q::tail ∧ v.addr = i ∧
    Dark vs p ∧ Dark vs v ∧ Dark vs q ∧
    (paint j vs p).shortcut = (paint j vs v).shortcut ∧
    (paint j vs q).shortcut = (paint j vs v).shortcut

theorem dark_iff (v : Loc) :
    (paint i vs v).shortcut ≠ none ↔ Dark vs v := by
  change (if v.addr ∈ vs.map Loc.addr then some i else v.shortcut) ≠ none ↔ _
  unfold Dark
  split <;> tauto

theorem triple_iff {k : Data} (lanes : ∀ b, k.lane b = (x.lane b).map (paint j vs)) :
    Deep k i ↔ Triple x j vs i := by
  constructor
  · rintro ⟨d,pre,p,v,q,tail,eq,addr,one,two,three,markers⟩
    rw [lanes] at eq
    obtain ⟨ps,ys,cut,rfl,rest⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨a,ys₁,rfl,rfl,rest₁⟩ := List.map_eq_cons_iff.mp rest
    obtain ⟨b,ys₂,rfl,rfl,rest₂⟩ := List.map_eq_cons_iff.mp rest₁
    obtain ⟨c,ys₃,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rest₂
    exact ⟨_,_,_,_,_,_,cut,addr,(dark_iff _).mp one,(dark_iff _).mp two,(dark_iff _).mp three,markers⟩
  rintro ⟨d,pre,p,v,q,tail,eq,addr,one,two,three,markers⟩
  exact ⟨d,pre.map (paint j vs),paint j vs p,paint j vs v,paint j vs q,tail.map (paint j vs),
    by rw [lanes,eq,List.map_append];rfl,addr,(dark_iff _).mpr one,
    (dark_iff _).mpr two,(dark_iff _).mpr three,markers⟩

theorem not_ends (a : State x root h) (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none) : ¬Dark vs l ∧ ¬Dark vs r := by
  have nd := (a.lanes d).unique
  rw [lane,List.map_append,List.map_cons,List.map_append,List.map_cons] at nd
  have p := List.nodup_cons.mp (List.nodup_append.mp nd).2.1
  exact ⟨not_or.mpr ⟨not_not.mpr west,fun m => p.1 (List.mem_append_left _ m)⟩,
    not_or.mpr ⟨not_not.mpr east,fun m =>
      (List.nodup_append.mp p.2).2.2 _ m _ List.mem_cons_self rfl⟩⟩

theorem after_mem (a : State x root h) (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (pos : x.lane b = xs ++ v::z::ys) (hit : v.addr ∈ vs.map Loc.addr) :
    z ∈ vs ∨ z = r := by
  have sub : vs ⊆ x.lane d := by intro v m;simp [lane,m]
  obtain ⟨mv,rfl⟩ := a.mem_marked (b:=b) (v:=v) (by simp [pos]) sub hit
  obtain ⟨as,bs,eq⟩ := List.append_of_mem mv
  have unique := (unique_slot (xs:=pre++l::as) (ys:=bs++r::tail) a pos
    (by simp [lane,eq])).2
  cases bs with
  | nil => exact .inr (List.cons.inj unique).1
  | cons w ws =>
    have e : z = w := (List.cons.inj unique).1
    exact .inl (by simp [eq,e])

theorem before_mem (a : State x root h) (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (pos : x.lane b = xs ++ v::z::ys) (hit : z.addr ∈ vs.map Loc.addr) :
    v ∈ vs ∨ v = l := by
  have sub : vs ⊆ x.lane d := by intro v m;simp [lane,m]
  obtain ⟨mz,rfl⟩ := a.mem_marked (b:=b) (v:=z) (by simp [pos]) sub hit
  obtain ⟨as,bs,eq⟩ := List.append_of_mem mz
  have unique := (unique_slot (d:=b) (pre:=xs++[v]) (tail:=ys) (v:=z)
    (xs:=pre++l::as) (ys:=bs++r::tail) a (by simp [pos]) (by simp [lane,eq])).1
  cases as using List.reverseRecOn with
  | nil =>
    right
    have u := congrArg List.getLast? unique
    rw [List.getLast?_concat,List.getLast?_concat] at u
    exact Option.some.inj u
  | append_singleton as w =>
    have e : xs++[v] = (pre++l::as)++[w] := by simpa using unique
    have u := congrArg List.getLast? e
    rw [List.getLast?_concat,List.getLast?_concat] at u
    exact .inl (by simp [eq,Option.some.inj u])

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
