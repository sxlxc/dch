module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseLine
import Mathlib.Tactic

/-! A cut crossed by the walk lies wholly in the current range.
Every old interior vertex except the two end marks is already masked. -/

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


theorem all_inside (lane : x.lane d = pre ++ l::(mid ++ r::tail))
    (br : Bracket (x.lane d) c l r)
    (mv : v ∈ x.lane d) (mark : v.shortcut = some c.addr) : v ∈ mid := by
  obtain ⟨τ,ord,run⟩ := br.run.exists
  have in_ := (run v mv).mp mark
  rw [lane,List.pairwise_append,List.pairwise_cons] at ord
  rw [lane] at mv
  rcases List.mem_append.mp mv with hit|hit
  · exact (in_.1.not_ge (ord.2.2 _ hit _ List.mem_cons_self).le).elim
  rcases List.mem_cons.mp hit with rfl|p
  · exact (in_.1.ne rfl).elim
  rcases List.mem_append.mp p with m|m
  · exact m
  rcases List.mem_cons.mp m with rfl|n
  · exact (in_.2.ne rfl).elim
  exact (in_.2.not_ge ((List.pairwise_cons.mp
    (List.pairwise_append.mp ord.2.1.2).2.1).1 _ n).le).elim

theorem inner_deep (lane : x.lane d = pre ++ l::(mid ++ r::tail))
    (mark : ∀ v ∈ mid, v.shortcut = some i)
    (first : mid.head? = some y) (last : mid.getLast? = some z)
    (mv : v ∈ mid) (ny : v.addr ≠ y.addr) (nz : v.addr ≠ z.addr) : Deep x v.addr := by
  obtain ⟨xs,ys,e⟩ := List.append_of_mem mv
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
      have ne (v) (m : v ∈ mid) : v.shortcut ≠ none := by rw [mark v m];simp
      exact ⟨d,pre++l::xs,a,v,b,bs++r::tail,by simp [lane,e],rfl,
        ne a (by simp [e]),ne v mv,ne b (by simp [e]),
        (mark a (by simp [e])).trans (mark v mv).symm,
        (mark b (by simp [e])).trans (mark v mv).symm⟩

def Shaded (x : Data) (past : List Loc) (i : ℕ) := Deep x i ∨ i ∈ past.map Loc.addr

def Outside (x : Data) (root : ℕ) (d : Bool) (h g : Heap) (past : List Loc) :=
  ∀ i ∉ root :: (x.cuts d).flatMap Cut.ids,
    g.lookup i = (h.lookup i).map (compress (Shaded x past) i)

theorem Outside.advance (a : Outside x root d h g past) (v : Loc) :
    Outside x root d h (deep g v) (past++[v]) := by
  intro i off
  have eq := a i off
  by_cases e : v.addr = i
  · subst i
    cases lk : h.lookup v.addr with
    | none => simp [deep,updField,eq,lk]
    | some row =>
      have saved : g.lookup v.addr = some (compress (Shaded x past) v.addr row) := by
        rw [eq,lk];rfl
      rw [deep,updField_lookup_self _ _ saved,Option.map_some]
      have hit : Shaded x (past++[v]) v.addr := .inr (by simp)
      unfold compress
      rw [ite_eq_left hit]
      split <;> simp
  rw [deep,updField_lookup_ne _ _ (mt Option.some.inj e),eq]
  have iff_ : Shaded x (past++[v]) i ↔ Shaded x past i := by
    simp only [Shaded,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton]
    simp [Ne.symm e]
  cases h.lookup i <;> simp only [Option.map_none,Option.map_some,compress,iff_]

theorem Outside.coalesce (a : Outside x root d h g past)
    (lane : x.lane d = pre ++ l::(mid ++ r::tail))
    (mark : ∀ v ∈ mid, v.shortcut = some i)
    (first : mid.head? = some y) (last : mid.getLast? = some z) :
    Outside x root d h (deep (deep g y) z) (past ++ mid) := by
  intro j off
  rw [((a.advance y).advance z) j off]
  have same : Shaded x ((past++[y])++[z]) j ↔ Shaded x (past++mid) j := by
    have left : y.addr ∈ mid.map Loc.addr := List.mem_map_of_mem (List.mem_of_head? first)
    have right : z.addr ∈ mid.map Loc.addr := List.mem_map_of_mem (List.mem_of_getLast? last)
    simp only [Shaded,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton]
    constructor
    · rintro (deep_|((old|rfl)|rfl))
      · exact .inl deep_
      · exact .inr (.inl old)
      · exact .inr (.inr left)
      exact .inr (.inr right)
    rintro (deep_|old|new)
    · exact .inl deep_
    · exact .inr (.inl (.inl old))
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp new
    by_cases b : v.addr = y.addr
    · exact .inr (.inl (.inr b))
    by_cases e : v.addr = z.addr
    · exact .inr (.inr e)
    exact .inl (inner_deep lane mark first last mv b e)
  cases h.lookup j <;> simp only [Option.map_none,Option.map_some,compress,same]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
