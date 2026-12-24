module

public import DCH.IntervalTree.SplitJournal
import Mathlib.Tactic

/-! Erase per-child metadata without changing any directory comparison,
cached extrema, zipper repair or measured running time. This lets the
same verified directory support mutable public node identities. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree
open Cslib.Algorithms.Lean
variable {α β : Type*}

def Child.map (f : α → β) (c : Child α) : Child β := ⟨f c.data,c.lo,c.hi⟩

def Directory.map (f : α → β) : Directory α → Directory β
  | .tip e => .tip (e.map f)
  | .fork lo hi k l r => .fork lo hi k (l.map f) (r.map f)

namespace Directory
@[simp] theorem map_low (f : α → β) (d : Directory α) : (d.map f).low = d.low := by cases d <;> rfl
@[simp] theorem map_high (f : α → β) (d : Directory α) : (d.map f).high = d.high := by cases d <;> rfl
@[simp] theorem map_link (f : α → β) (a b : Directory α) : (link a b).map f = link (a.map f) (b.map f) := by simp [link,map]

@[simp] theorem map_entries (f : α → β) (d : Directory α) : (d.map f).page.entries = d.page.entries.map (Child.map f) := by
  induction d <;> simp_all [map,page,Page.entries]

def Frame.map (f : α → β) : Frame α → Frame β
  | .left s => .left (s.map f)
  | .right s => .right (s.map f)

def Focus.map (f : α → β) (site : Focus α) : Focus β := ⟨site.entry.map f,site.path.map (Frame.map f)⟩

theorem map_seek (f : α → β) (x : ℝ) (d : Directory α) (fs : List (Frame α)) :
    seek x (d.map f) (fs.map (Frame.map f)) = ⟨(seek x d fs).ret.map f,(seek x d fs).time⟩ := by
  induction d generalizing fs with
  | tip => rfl
  | fork lo hi k l r il ir =>
    by_cases c : x < k
    · simpa only [map,seek,c,ite_true,List.map_cons,Frame.map] using congrArg (fun v : TimeM ℕ (Focus β) => (⟨v.ret,v.time+2⟩ : TimeM ℕ _)) (il (.left r::fs))
    · simpa only [map,seek,c,ite_false,List.map_cons,Frame.map] using congrArg (fun v : TimeM ℕ (Focus β) => (⟨v.ret,v.time+2⟩ : TimeM ℕ _)) (ir (.right l::fs))

theorem map_close (f : α → β) (fs : List (Frame α)) (d : Directory α) :
    close (fs.map (Frame.map f)) (d.map f) = ⟨(close fs d).ret.map f,(close fs d).time⟩ := by
  have enc (field : Frame α) (p : Directory α) : (field.map f).enclose (p.map f) = (field.enclose p).map f := by
    cases field <;> simp [Frame.enclose,Frame.map]
  induction fs generalizing d with
  | nil => rfl
  | cons a fs ih => simp [close,enc,ih]

theorem map_collect (f : α → β) (d : Directory α) (acc : List (Child α)) :
    collect (d.map f) (acc.map (Child.map f)) = ⟨(collect d acc).ret.map (Child.map f),(collect d acc).time⟩ := by
  induction d generalizing acc with
  | tip => rfl
  | fork a b k l r il ir => simp [map,collect,il,ir]

theorem map_pairs (f : α → β) (ds : List (Directory α)) :
    pairs (ds.map (map f)) = ⟨(pairs ds).ret.map (map f),(pairs ds).time⟩ := by
  induction ds using pairs.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b xs ih => simp [pairs,ih]

theorem map_collapse (f : α → β) (fallback : Directory α) (ds : List (Directory α)) :
    collapse (fallback.map f) (ds.map (map f)) = ⟨(collapse fallback ds).ret.map f,(collapse fallback ds).time⟩ := by
  induction ds using collapse.induct fallback with
  | case1 | case2 => simp [collapse]
  | case3 a b xs batch ih =>
    simp only [List.map_cons,collapse] at ⊢
    have pass := map_pairs f (a::b::xs)
    simp only [List.map_cons] at pass
    dsimp only [batch] at ih
    simp only [pass,ih]

theorem map_build (f : α → β) (fallback : Child α) (xs : List (Child α)) :
    build (fallback.map f) (xs.map (Child.map f)) = ⟨(build fallback xs).ret.map f,(build fallback xs).time⟩ := by
  have tips : (xs.map (Child.map f)).map tip = (xs.map tip).map (map f) := by simp [Function.comp_def,map]
  simp only [build,tips,List.length_map]; rw [show tip (fallback.map f) = (tip fallback).map f from rfl,map_collapse]

end Directory
namespace Store

def map (f : α → β) (p : Store α) : Store β := ⟨p.arity,p.dir.map f⟩

theorem map_pack (f : α → β) (c : Child α) (xs : List (Child α)) (n : ℕ) :
    pack (c.map f) (xs.map (Child.map f)) n = ⟨(pack c xs n).ret.map f,(pack c xs n).time⟩ := by simp [pack,map,Directory.map_build]

theorem map_repair (f : α → β) (g : ℕ) (s : Store α) (c : Directory.Focus α) (v : Growth (Child α)) :
    repair g (s.map f) (c.map f) (v.map (Child.map f)) =
      ⟨(repair g s c v).ret.map (map f),(repair g s c v).time⟩ := by
  cases v with
  | one a =>
    have done := Directory.map_close f c.path (.tip a)
    simp only [Directory.map] at done
    simp [repair,map,Directory.Focus.map,Growth.map,done]
  | two a b =>
    let ab := Directory.link (.tip a) (.tip b)
    have done := Directory.map_close f c.path ab
    have all := Directory.map_collect f (Directory.close c.path ab).ret []
    simp only [List.map_nil] at all
    change Directory.close _ (Directory.link (.tip (a.map f)) (.tip (b.map f))) = _ at done
    simp only [repair,map,Directory.Focus.map,Growth.map,done,all,←List.map_take,←List.map_drop,map_pack]
    split <;> rfl

end Store
end DCH.IntervalTree.BTree
