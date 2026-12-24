module
public import DCH.Unified.Merger.DisjointCoreBack.Input
public import DCH.Unified.Merger.SpineBack.PinWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

namespace Wipe
open DisjointCoreBack.Hull
open FingerTree24Mut (Step)
variable {h k f : Heap} {s : Mem} {v : Loc} {vs : List Loc} {a b end_ : Word}

/-- Before renewal endpoints have been published, a new cut has a nil exit.
Advance one locator there. A retained cut with an exit takes one jump. -/
inductive Next (h : Heap) : Word → Word → Prop
  | free {i w} (plain : Field h i 7 .nil) (step : Field h i 1 w) : Next h (.ptr i) w
  | fresh {i j w} (hit : Field h i 7 (.ptr j)) (empty : Field h j 9 .nil)
      (step : Field h i 1 w) : Next h (.ptr i) w
  | skip {i j l w} (hit : Field h i 7 (.ptr j)) (exit : Field h j 9 (.ptr l))
      (dest : Field h l 6 w) : Next h (.ptr i) w

def first (stop : Word) : List Loc → Word
  | [] => stop
  | v::_ => .ptr v.addr

def Route (h : Heap) (vs : List Loc) (stop : Word) :=
  ∀ l v r, vs = l ++ v::r → Word.ptr v.addr ≠ stop ∧ v.cache ∈ h ∧
    Field h v.addr 2 (.ptr v.cache) ∧ Next h (.ptr v.addr) (first stop r)

def wipe (h : Heap) (vs : List Loc) := vs.foldl (fun g v => updField g (some v.cache) 8 .nil) h

@[simp] theorem keys : (wipe h vs).keys = h.keys := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih => rw [wipe,List.foldl_cons,←wipe,ih,updField_keys]

theorem off {i : ℕ} (n : i ∉ vs.map Loc.cache) : (wipe h vs).lookup i = h.lookup i := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at n
    rw [wipe,List.foldl_cons,←wipe,ih n.2,updField_lookup_ne _ _ (mt Option.some.inj (Ne.symm n.1))]

theorem Route.wipe (p : Route h vs end_) (ls : List Loc) : Route (Wipe.wipe h ls) vs end_ := by
  have move {i j w} (ne : j ≠ 8) (a : Field h i j w) : Field (Wipe.wipe h ls) i j w := by
    clear p
    induction ls generalizing h with
    | nil => exact a
    | cons u us ih =>
      rw [Wipe.wipe,List.foldl_cons,←Wipe.wipe]
      apply ih
      exact a.keep (.inr ne)
  intro l v r e
  obtain ⟨n,m,c,t⟩ := p _ _ _ e
  refine ⟨n,by rwa [←Finmap.mem_keys,keys,Finmap.mem_keys],move (by decide) c,?_⟩
  generalize first end_ r = e2 at t ⊢
  cases t with
  | free a b => exact .free (move (by decide) a) (move (by decide) b)
  | fresh a b c => exact .fresh (move (by decide) a) (move (by decide) b) (move (by decide) c)
  | skip a b c => exact .skip (move (by decide) a) (move (by decide) b) (move (by decide) c)

def hop : Micro := .seq (.read 1 7 3)
  (.ifEq 3 8 (.read 1 1 1) (.seq (.read 3 9 4) (.ifEq 4 8 (.read 1 1 1) (.read 4 6 1))))

theorem hop_exec (sp : Split s.heap h f) (cur : s.reg 1 = a) (nil : s.reg 8 = .nil)
    (t : Next h a b) :
    ∃ y, hop.exec s = some y ∧ y.reg 1 = b ∧ y.reg 0 = s.reg 0 ∧ y.reg 8 = .nil ∧
      y.reg 2 = s.reg 2 ∧ y.heap = s.heap := by
  cases t with
  | free a st =>
    obtain ⟨_,lk,e⟩ := a
    obtain ⟨_,rd,u⟩ := st
    cases Option.some.inj (lk.symm.trans rd)
    exact ⟨(s.put 3 .nil).put 1 b,by
      simp +decide [hop,Step.exec,cur,nil,sp.read lk,e,u,Store.put],rfl,rfl,nil,rfl,rfl⟩
  | @fresh i j _ a empty st =>
    obtain ⟨_,lk,e⟩ := a
    obtain ⟨_,rd,d⟩ := empty
    obtain ⟨_,q,u⟩ := st
    cases Option.some.inj (lk.symm.trans q)
    exact ⟨((s.put 3 (.ptr j)).put 4 .nil).put 1 b,by
      simp +decide [hop,Step.exec,cur,nil,sp.read lk,e,sp.read rd,d,u,Store.put],
      rfl,rfl,nil,rfl,rfl⟩
  | @skip i j l w a b c =>
    obtain ⟨_,lk,e⟩ := a
    obtain ⟨_,rd,d⟩ := b
    obtain ⟨_,at_,u⟩ := c
    exact ⟨((s.put 3 (.ptr j)).put 4 (.ptr l)).put 1 b,by
      simp +decide [hop,Step.exec,cur,nil,sp.read lk,e,sp.read rd,d,sp.read at_,u,Store.put],
      rfl,rfl,nil,rfl,rfl⟩

end Wipe

end DCH.Unified.Merger.SpineBack
