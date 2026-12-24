module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.ArchivePath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine DCH.Unified.JoinDelete DisjointCore DisjointCoreBack MergerBands
open DisjointCoreCreate.Archive (firstId top)
open DisjointCoreWindow.ArchivePath (Walk)
open TieBookWrapper (Heap)

structure FreshSites (z : Segment) where
  plain : List ℕ
  crossing : List ℕ
  order : plain ++ crossing = z.fresh.map SiteData.addr
  distinct : (plain ++ crossing).Nodup

def FreshSites.ports {z : Segment} (f : FreshSites z) := segmentPorts z f.plain f.crossing

def FreshSites.link {z : Segment} (f : FreshSites z) (h : Heap) := linkHeap h f.plain f.crossing

@[simp] theorem FreshSites.keys {z : Segment} (f : FreshSites z) (h : Heap) :
    (f.link h).keys = h.keys := linkHeap_keys ..

structure FreshSites.Ready {z : Segment} (f : FreshSites z) (h : Heap) : Prop where
  plain : Walk h 1 f.plain
  crossing : Walk h 1 f.crossing

theorem FreshSites.Ready.joined {z : Segment} {f : FreshSites z} {h : Heap} (a : f.Ready h) :
    Walk (f.link h) 1 (z.fresh.map SiteData.addr) :=
  f.order ▸ linkHeap_forward a.plain a.crossing f.distinct

/-- Prefer the first non-null pointer, including when one or both chains are empty. -/
def firstWord (a b : Word) : Word := if a = .nil then b else a

@[simp] theorem optPtr_or (a b : Option ℕ) :
    optPtr (a.or b) = firstWord (optPtr a) (optPtr b) := by cases a <;> simp [firstWord,optPtr]

@[simp] theorem optPtr_eq_nil (a : Option ℕ) : optPtr a = .nil ↔ a = none := by
  cases a <;> simp [optPtr]

@[simp] theorem optPtr_none : optPtr none = .nil := rfl
@[simp] theorem optPtr_some (i : ℕ) : optPtr (some i) = .ptr i := rfl

def segmentHead : Source 8 := .first 0 (.copy 2)
def segmentTail : Source 8 := .first 3 (.copy 1)

def segmentScanRoute (i : Fin 16) : Source 8 := if i = 0 then segmentHead else .nil

def segmentEndsRoute : Fin 16 → Source 8 :=
  ![.copy 4,.copy 5,segmentHead,segmentTail,
    .ifNil 0 (.first 2 (.copy 5)) (.copy 0),
    .ifNil 0 (.ifNil 2 (.copy 4) (.copy 3)) segmentTail,
    .ifNil 4 (.copy 6) .nil,.nil,.nil,.copy 6,.nil,.nil,.nil,.nil,.nil,.nil]

def segmentRoute (i : Fin 32) : Option (Source 8) :=
  Fin.addCases (m := 16) (n := 16) (some ∘ segmentScanRoute) (some ∘ segmentEndsRoute) i

theorem segmentRoute_spec {z : Segment} (f : FreshSites z) (d : Fin 32 → Word) :
    routed segmentRoute f.ports d = z.input := by
  have head := congrArg List.head? f.order
  have tail := congrArg List.getLast? f.order
  simp only [List.head?_append] at head
  simp only [List.getLast?_append] at tail
  funext i
  refine Fin.addCases (m := 16) (n := 16) (fun j => ?_) (fun j => ?_) i
  · rw [Segment.input,Banks.left_reg]
    simp only [routed,segmentRoute,Fin.addCases_left,Function.comp_apply,Option.map_some,Option.getD_some]
    fin_cases j <;> simp [segmentScanRoute,segmentHead,Source.first,Source.value,
      FreshSites.ports,segmentPorts,Segment.args,top,firstId,←head,front,firstWord]
  · rw [Segment.input,show Fin.natAdd 16 j = Banks.right 16 16 j from rfl,Banks.right_reg,
      show Banks.right 16 16 j = Fin.natAdd 16 j from rfl]
    simp only [routed, segmentRoute, Fin.addCases_right, Function.comp_apply, Option.map_some, Option.getD_some]
    cases l : f.plain <;> cases r : f.crossing <;> cases p : z.pre <;>
      fin_cases j <;> simp [segmentEndsRoute,segmentHead,segmentTail,
        Source.first,Source.value,FreshSites.ports,segmentPorts,Segment.ends,Ends.regs,
        Ends.left,Ends.right,Ends.top,firstId,←head,←tail,l,r,p,front,firstWord]

end DCH.Unified.Merger.PhysMergerFinal.BackPrep
