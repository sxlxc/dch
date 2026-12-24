module

public import DCH.Parametric.TicketTreeHit
import Mathlib.Tactic

/-! The fresh list has at most two rows, the payload and the tree node.
Link its tail directly to the chart release list and keep all logical fields. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


open Arena (front SpineAt)
abbrev Spine := SpineAt (F:=4) 5
abbrev Record := Fin 6 → Word
abbrev Wide := PointerMachine.Store 24 6

variable {h k frame : ArenaRows} {xs ys : List ℕ} {r : Record} {a : ℕ}

def stitch : Script 24 6 := .seq (assign (.clear 22))
  (.branch (.equal 19 22) (assign (.copy 23 19))
    (.seq (load 19 5 20)
      (.branch (.equal 20 22) (.atom (.write 19 5 23)) (.atom (.write 20 5 23)))))

def tailLink (h : ArenaRows) (a : ℕ) (r : Record) (xs : List ℕ) :=
  h.insert a (Function.update r 5 (front xs .nil))

theorem tail_data (rd : h.lookup a=some r) (xs : List ℕ) :
    Arena.project (F:=4) (tailLink h a r xs)=Arena.project h := by
  apply Finmap.ext_lookup
  intro i
  by_cases eq : i=a
  · subst i
    simp only [Arena.project_lookup,tailLink,Finmap.lookup_insert,rd,Option.map_some,Option.some.injEq]
    funext j;fin_cases j <;> rfl
  · simp [tailLink,Finmap.lookup_insert_of_ne _ eq]

theorem spine_transfer (ok : Spine h xs) (same : ∀ i∈xs,k.lookup i=h.lookup i) :
    Spine k xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨r,rd,field⟩,old⟩ := ok
    exact ⟨⟨r,(same a (.head _)).trans rd,field⟩,ih old (fun i hi => same i (.tail _ hi))⟩

theorem tail_spine (ok : Spine h xs) (miss : a∉xs) (r : Record) :
    Spine (tailLink h a r xs) (a::xs) := by
  refine ⟨⟨_,Finmap.lookup_insert _,Function.update_self ..⟩,spine_transfer ok ?_⟩
  exact fun i m => Finmap.lookup_insert_of_ne _ (fun eq => miss (eq ▸ m))

theorem spine_meta (ok : Spine h xs) (sub : h.keys⊆k.keys)
    (same : ∀ i∈h.keys,Arena.metadata (F:=4) k i=Arena.metadata h i) : Spine k xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨r,rd,field⟩,old⟩ := ok
    have live := Finmap.mem_of_lookup_eq_some rd
    obtain ⟨v,hit⟩ := Finmap.mem_iff.mp (sub live)
    refine ⟨⟨v,hit,?_⟩,ih old⟩
    have word := congrFun (same a live) 1
    simp only [Arena.metadata,rd,hit,Option.map_some,Option.getD_some] at word
    exact word.trans field

structure Joined (h k : ArenaRows) (ys xs : List ℕ) (s t : Wide) : Prop where
  data : Arena.project (F:=4) k=Arena.project h
  other : ∀i,i∉ys → k.lookup i=h.lookup i
  spine : Spine k (ys++xs)
  head : t.reg 19=front (ys++xs) .nil
  held : ∀i : Fin 24, i.val<19 → t.reg i=s.reg i

end DCH.Parametric.Outer.Catalog.TicketTree
