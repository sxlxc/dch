module

public import DCH.Unified.Merger.DirectLinks.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Merge

def Sorted (xs : List Site) :=
  xs.Pairwise fun a b => a.point.1 < b.point.1

def Input (h : Rows 10) : List Site → Prop
  | [] => True
  | a::xs => (∃ r v, h.lookup a.addr = some r ∧ r 1 = front xs ∧ r 2 = .ptr a.cache ∧
      r 4 = .nil ∧ h.lookup a.cache = some v ∧ v 0 = .scalar a.point.1 ∧
      v 1 = .scalar a.point.2) ∧ Input h xs

def step : Step regs 10 := .ifEq 11 8 (.clear 10) (.seqList [
  .read 10 2 12, .read 11 2 13, .read 12 0 14, .read 13 0 15,
  .ifLt 14 15 (.read 10 1 10) (.ifLt 15 14 (.read 11 1 11) (.seqList [
    .read 12 1 14, .read 13 1 15,
    .ifEq 14 15 (.seq (.write 10 4 11) (.write 11 4 10)) .skip,
    .read 10 1 10,.read 11 1 11]))])

def loop : Code := repeatWhileNeq 10 8 8 (step.toRoutine 8)

def support (xs ys : List Site) := (xs ++ ys).map Site.addr

structure Effect (h g : Rows 10) (xs ys : List Site) : Prop where
  keys : g.keys = h.keys
  other : ∀ i, i ∉ support xs ys → g.lookup i = h.lookup i
  keep : ∀ i f, f ≠ 4 → fieldAt g i f = fieldAt h i f
  left : ∀ a ∈ xs, TwinAt g a ys
  right : ∀ a ∈ ys, TwinAt g a xs

variable {a b : Site} {xs ys : List Site} {h g : Rows 10}

theorem in_addresses (a : Site) (m : a ∈ xs) :
    a.addr ∈ addresses xs ∧ a.cache ∈ addresses xs :=
  ⟨List.mem_flatMap.mpr ⟨a,m,by simp⟩,List.mem_flatMap.mpr ⟨a,m,by simp⟩⟩

theorem Input.move (x : Input h xs) (eq : ∀ i ∈ addresses xs, g.lookup i = h.lookup i) :
    Input g xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨r,v,l,n,c,z,k,u,w⟩,tl⟩ := x
    exact ⟨⟨r,v,(eq _ (.head _)).trans l,n,c,z,(eq _ (.tail _ (.head _))).trans k,u,w⟩,
      ih tl (fun _ m => eq _ (.tail _ (.tail _ m)))⟩

theorem Input.nil (x : Input h xs) (m : a ∈ xs) : fieldAt h a.addr 4 = .nil := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    obtain ⟨⟨_,_,l,_,_,z,_⟩,tl⟩ := x
    rcases List.mem_cons.mp m with rfl|m
    · exact (at_read l _).trans z
    exact ih tl m

theorem add (x : TwinAt h a ys) (ne : a.point ≠ b.point) : TwinAt h a (b::ys) := by
  rcases x with ⟨z,n⟩ | ⟨c,m,w,e⟩
  · exact .inl ⟨z,by simp [ne,n]⟩
  exact .inr ⟨c,.tail _ m,w,e⟩

theorem miss (z : fieldAt h a.addr 4 = .nil)
    (lt : ∀ b ∈ ys, a.point.1 < b.point.1) : TwinAt h a ys := by
  refine .inl ⟨z,?_⟩
  intro m
  obtain ⟨b,k,e⟩ := List.mem_map.mp m
  exact (lt b k).ne (congrArg Prod.fst e.symm)

def patch (h : Rows 10) (a b : Site) (r v : Row) :=
  if a.point.2 = b.point.2 then
    (h.insert a.addr (Function.update r 4 (.ptr b.addr))).insert b.addr
      (Function.update v 4 (.ptr a.addr)) else h

theorem patch_out (r v : Row) {i : ℕ} (l : i ≠ a.addr) (m : i ≠ b.addr) :
    (patch h a b r v).lookup i = h.lookup i := by
  unfold patch;split
  · rw [Finmap.lookup_insert_of_ne _ m,Finmap.lookup_insert_of_ne _ l]
  rfl

theorem patch_keep {r v : Row} (l : h.lookup a.addr = some r) (m : h.lookup b.addr = some v) :
    (patch h a b r v).keys = h.keys ∧
    ∀ i f, f ≠ 4 → fieldAt (patch h a b r v) i f = fieldAt h i f := by
  unfold patch;split
  · refine ⟨by rw [keys_insert_eq,keys_insert_eq,Finset.insert_eq_of_mem
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some l)),Finset.insert_eq_of_mem
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some m))],?_⟩
    intro i f ne
    by_cases e : i = b.addr
    · subst i; simp [fieldAt,m,ne]
    by_cases k : i = a.addr
    · subst i; simp [fieldAt,l,ne,e]
    simp [fieldAt,e,k]
  exact ⟨rfl,fun _ _ _ => rfl⟩

end Merge

end DCH.Unified.Merger.DirectLinks
