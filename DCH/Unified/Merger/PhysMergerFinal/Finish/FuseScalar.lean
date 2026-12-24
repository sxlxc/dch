module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDeep
import Mathlib.Tactic

/-! Characterize the final mask by the three sets touched during the
sweep: the old scalar marks, the whole span, and its two end marks. -/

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


theorem paint_off (a : State x root h)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none)
    {bs ts : List Loc} {p q : Loc} (pos : x.lane b = bs ++ p::v::q::ts)
    (two : Dark vs v) (hit : v.addr ∉ vs.map Loc.addr) :
    p.addr ∉ vs.map Loc.addr ∧ q.addr ∉ vs.map Loc.addr := by
  have n : v ∉ vs := fun m => hit (List.mem_map_of_mem m)
  obtain ⟨lo,hi⟩ := not_ends a lane west east
  constructor
  · intro m
    have eq := (after_mem a lane pos m).resolve_left n
    exact hi (eq ▸ two)
  intro m
  have adj : x.lane b = (bs++[p]) ++ v::q::ts := by simp [pos]
  have eq := (before_mem a lane adj m).resolve_left n
  exact lo (eq ▸ two)

theorem Triple.shaded (t : Triple x j vs i) (a : State x root h)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none) : Shaded x vs i := by
  obtain ⟨b,bs,p,v,q,ts,pos,rfl,one,two,three,same⟩ := t
  by_cases hit : v.addr ∈ vs.map Loc.addr
  · exact .inr hit
  obtain ⟨off,far⟩ := paint_off a lane west east pos two hit
  refine .inl ⟨_,_,_,_,_,_,pos,rfl,one.resolve_right off,two.resolve_right hit,
    three.resolve_right far,?_⟩
  simpa [paint,off,hit,far] using same

theorem Triple.tips (t : Triple x j vs i) (a : State x root h)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none)
    (first : vs.head? = some y) (last : vs.getLast? = some z) : i ≠ y.addr ∧ i ≠ z.addr := by
  obtain ⟨b,bs,p,v,q,ts,pos,rfl,one,_,three,_⟩ := t
  have mv : v ∈ x.lane b := by simp [pos]
  have sub : vs ⊆ x.lane d := by intro w m;simp [lane,m]
  obtain ⟨lo,hi⟩ := not_ends a lane west east
  have same (w) (m : w ∈ vs) (eq : v.addr = w.addr) : v = w ∧ b = d := by
    obtain ⟨vv,side⟩ := a.mem_marked (vs:=[w]) mv (d:=d) (by simpa using sub m)
      (List.mem_map.mpr ⟨w,List.mem_cons_self,eq.symm⟩)
    exact ⟨List.mem_singleton.mp vv,side⟩
  constructor
  · intro e
    obtain ⟨rfl,eq⟩ := same y (List.mem_of_head? first) e
    subst b
    obtain ⟨ys,cut⟩ := List.head?_eq_some_iff.mp first
    have key := (unique_slot a (d:=d) (pre:=bs++[p]) (v:=v) (tail:=q::ts)
      (xs:=pre++[l]) (ys:=ys++r::tail) (by simp [pos]) (by simp [lane,cut])).1
    have ne : p = l := Option.some.inj (by simpa using congrArg List.getLast? key)
    exact lo (ne ▸ one)
  intro e
  obtain ⟨rfl,eq⟩ := same z (List.mem_of_getLast? last) e
  subst b
  obtain ⟨ys,cut⟩ := List.getLast?_eq_some_iff.mp last
  have key := (unique_slot a (d:=d) (pre:=bs++[p]) (v:=v) (tail:=q::ts)
    (xs:=pre++l::ys) (ys:=r::tail) (by simp [pos]) (by simp [lane,cut])).2
  exact hi ((List.cons.inj key).1 ▸ three)

theorem shaded_triple (a : State x root h) (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none)
    (first : vs.head? = some y) (last : vs.getLast? = some z)
    (m : Shaded x vs i) (ny : i ≠ y.addr) (nz : i ≠ z.addr) : Triple x j vs i := by
  by_cases hit : i ∈ vs.map Loc.addr
  case neg =>
    obtain ⟨_,_,_,_,_,_,pos,eq,p,q,t,same⟩ := m.resolve_right hit
    subst i
    obtain ⟨off,far⟩ := paint_off a lane west east pos (.inl q) hit
    exact ⟨_,_,_,_,_,_,pos,rfl,.inl p,.inl q,.inl t,by simpa [paint,off,hit,far] using same⟩
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
  obtain ⟨xs,ys,e⟩ := List.append_of_mem mv
  have dark (w) (m : w ∈ vs) : Dark vs w := .inr (List.mem_map_of_mem m)
  cases xs using List.reverseRecOn with
  | nil =>
    rw [e,List.nil_append,List.head?_cons] at first
    exact (ny (congrArg Loc.addr (Option.some.inj first))).elim
  | append_singleton xs a =>
    cases ys with
    | nil =>
      rw [e,List.getLast?_concat] at last
      exact (nz (congrArg Loc.addr (Option.some.inj last))).elim
    | cons b bs =>
      exact ⟨d,pre++l::xs,a,v,b,bs++r::tail,by simp [lane,e],rfl,
        dark a (by simp [e]),dark v mv,dark b (by simp [e]),by simp [paint,e]⟩

theorem depth {k : Data} (a : State x root h)
    (lanes : ∀ b, k.lane b = (x.lane b).map (paint j vs))
    (lane : x.lane d = pre ++ l::(vs ++ r::tail))
    (west : l.shortcut = none) (east : r.shortcut = none)
    (first : vs.head? = some y) (last : vs.getLast? = some z) :
    Deep k i ↔ Shaded x vs i ∧ i ≠ y.addr ∧ i ≠ z.addr := by
  rw [triple_iff lanes]
  exact ⟨fun m => ⟨m.shaded a lane west east,m.tips a lane west east first last⟩,
    fun m => shaded_triple a lane west east first last m.1 m.2.1 m.2.2⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
