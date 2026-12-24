module

public import DCH.Parametric.RecordRun
public import DCH.Parametric.LiftPatch
import Mathlib.Tactic

/-! Each current named chunk owns its original input references. Whole
block installation and local deletion repair operate on those references
in the original stream order. Exterior lookup follows the same physical
neighbor searches as the ordinary catalog. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.RecordCatalog
open Kinetic ChainTree IntervalTree Cslib.Algorithms.Lean Sentinels.Symbolic.RecordKeys
open scoped Classical

structure Bundle where
  rows : List Row
  first : Option Row
  last : Option Row

def bundle (xs : List Row) : Bundle := ⟨xs,xs.head?,xs.getLast?⟩
def bundleOf (tag : Point→ℕ) (c : Piece) := bundle (c.points.map (Row.ofPoint tag))
abbrev Table := ℕ→Bundle
def empty : Table := fun _ => bundle []
def Valid (tag : Point→ℕ) (b : Table) (cs : List Piece) := ∀ c∈cs,b c.name=bundleOf tag c

def chunks (base : ℕ) : List (List Row)→List (ℕ×Bundle)
  | [] => []
  | []::xs => chunks base xs
  | (a::rs)::xs => (base,bundle (a::rs))::chunks (base+1) xs

theorem chunks_of (tag : Point→ℕ) (base : ℕ) (xs : List (List Point)) :
    chunks base (xs.map (List.map (Row.ofPoint tag)))=(pieces base xs).map (fun c => (c.name,bundleOf tag c)) := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | nil => exact ih base
    | cons p ps => exact congrArg ((base,bundle ((p::ps).map (Row.ofPoint tag)))::·) (ih (base+1))

def born (base h : ℕ) (rs : List Row) := chunks base (packList h rs)
theorem born_of (tag : Point→ℕ) (base h : ℕ) (ls : List Point) :
    born base h (ls.map (Row.ofPoint tag))=((build base h ls).ret.born).map (fun c => (c.name,bundleOf tag c)) := by
  rw [born,Lifted.pack_map,chunks_of];rfl

def clear (b : Table) (cs : List Piece) : Table := cs.foldl (fun m c => Function.update m c.name (bundle [])) b
def install (b : Table) : List (ℕ×Bundle)→Table
  | [] => b
  | (i,r)::zs => Function.update (install b zs) i r

theorem clear_out (b : Table) (cs : List Piece) (i : ℕ) (out : i∉cs.map Piece.name) : clear b cs i=b i := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    change clear (Function.update b c.name (bundle [])) cs i=_
    simp only [List.map_cons,List.mem_cons,not_or] at out
    rw [ih _ out.2,Function.update_of_ne out.1]

theorem install_at (b : Table) (rs : List (ℕ×Bundle)) (i : ℕ) (z : Bundle) (m : (i,z)∈rs)
    (unique : ∀ a∈rs,a.1=i → a.2=z) : install b rs i=z := by
  induction rs with
  | nil => simp at m
  | cons a rs ih =>
    obtain ⟨k,v⟩ := a
    by_cases eq : i=k
    · subst k;rw [install,Function.update_self];exact unique _ List.mem_cons_self rfl
    · rw [install,Function.update_of_ne eq]
      exact ih ((List.mem_cons.mp m).resolve_left (fun c => eq (congrArg Prod.fst c))) (fun a ma => unique _ (List.mem_cons_of_mem _ ma))

theorem install_out (b : Table) (rs : List (ℕ×Bundle)) (i : ℕ) (out : i∉rs.map Prod.fst) : install b rs i=b i := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨k,v⟩ := a;simp only [List.map_cons,List.mem_cons,not_or] at out
    rw [install,Function.update_of_ne out.1,ih out.2]

def splice (p : Point) (fresh : List Row) : List Row→List Row
  | [] => []
  | r::rs => if r.point=p then fresh++rs else r::splice p fresh rs

theorem splice_of (tag : Point→ℕ) (p : Point) (fresh xs : List Point) :
    splice p (fresh.map (Row.ofPoint tag)) (xs.map (Row.ofPoint tag))=(Merger.splice p fresh xs).map (Row.ofPoint tag) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases e : a=p <;> simp [splice,Merger.splice,e,Row.ofPoint,ih,List.map_append]

def optionalRows (b : Table) (o : Option Piece) := o.toList.flatMap (fun c => (b c.name).rows)
def retiredRows (b : Table) (cs : List Piece) := cs.flatMap (fun c => ((b c.name).rows.map Row.ticket))

theorem retired_of (tag : Point→ℕ) (b : Table) (cs : List Piece) (ok : Valid tag b cs) :
    retiredRows b cs=cs.flatMap (fun c => c.points.map tag) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have first := ok c List.mem_cons_self
    have tail := ih (fun a m => ok a (List.mem_cons_of_mem _ m))
    change ((b c.name).rows.map Row.ticket)++retiredRows b cs=_
    rw [first,tail];simp [bundleOf,bundle,Row.ofPoint,Function.comp_def]

theorem optional_of (tag : Point→ℕ) (b : Table) (o : Option Piece) (ok : Valid tag b o.toList) :
    optionalRows b o=(optPoints o).map (Row.ofPoint tag) := by
  cases o with
  | none => rfl
  | some c => simp [optionalRows,optPoints,ok c (by simp),bundleOf,bundle]

def fragment (b : Table) (z : Neighbors3 Piece) (p : Point) (fresh : List Row) :=
  optionalRows b z.before ++ splice p fresh (b z.center.name).rows ++ optionalRows b z.after_

theorem fragment_of (tag : Point→ℕ) (b : Table) (z : Neighbors3 Piece) (p : Point) (fresh : List Point)
    (ok : Valid tag b (z.before.toList++[z.center]++z.after_.toList)) :
    fragment b z p (fresh.map (Row.ofPoint tag))=(Catalog.fragment z p fresh).map (Row.ofPoint tag) := by
  have l : Valid tag b z.before.toList := fun c m => ok _ (List.mem_append_left _ (List.mem_append_left _ m))
  have r : Valid tag b z.after_.toList := fun c m => ok _ (List.mem_append_right _ m)
  have center := ok z.center (by simp)
  simp only [fragment,Catalog.fragment,optional_of tag b _ l,optional_of tag b _ r,center,bundleOf,bundle,
    splice_of,List.map_append]

theorem focused {s : Tree} {p : Point} {z : Neighbors3 Piece} (got : (focusCall (key p) s).ret=some z) :
    ∀ c∈z.before.toList++[z.center]++z.after_.toList,c∈sequence s := by
  cases s with
  | none => contradiction
  | some t =>
    change some (focus3 (key p) t.tree)=some z at got
    obtain rfl := Option.some.inj got
    obtain ⟨l,r,src,eq⟩ := focus3_spec (key p) t.tree
    rw [eq];change ∀ c∈l.getLast?.toList++[_]++r.head?.toList,c∈items t.tree
    rw [src];intro c member
    simp only [List.mem_append,List.mem_singleton,Option.mem_toList] at member
    rcases member with (ml|ctr)|mr
    · exact List.mem_append_left _ (List.mem_of_mem_getLast? ml)
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl ctr))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_head? mr))

def outside (b : Table) (s : Tree) (left : Bool) : Option Piece→TimeM ℕ (Option Row)
  | none => ⟨none,1⟩
  | some c =>
    let z := focusCall (key c.last) s
    let n := z.ret.bind (if left then Neighbors3.before else Neighbors3.after_)
    ⟨n.bind (fun a => if left then (b a.name).last else (b a.name).first),z.time+3⟩

theorem outside_of (tag : Point→ℕ) (b : Table) (s : Tree) (ok : Valid tag b (sequence s)) (o : Option Piece) :
    (outside b s true o).ret=(outsideLeft s o).ret.map (Row.ofPoint tag) ∧
    (outside b s false o).ret=(outsideRight s o).ret.map (Row.ofPoint tag) := by
  cases o with
  | none => exact ⟨rfl,rfl⟩
  | some c =>
    cases eq : (focusCall (key c.last) s).ret with
    | none => simp [outside,outsideLeft,outsideRight,eq]
    | some z =>
      have sub := focused eq
      have le (a : Piece) (m : z.before=some a) : (b a.name).last=some (Row.ofPoint tag a.last) := by
        rw [ok a (sub a (by simp [m]))];change (a.points.map (Row.ofPoint tag)).getLast?=_;rw [List.getLast?_map,show a.points.getLast?=some a.last from a.endpoint];rfl
      have ri (a : Piece) (m : z.after_=some a) : (b a.name).first=some (Row.ofPoint tag a.first) := by
        rw [ok a (sub a (by simp [m]))];rfl
      constructor
      · cases l : z.before <;> simp [outside,outsideLeft,eq,l,le]
      · cases r : z.after_ <;> simp [outside,outsideRight,eq,r,ri]

structure Window where
  gone : List Piece
  added : List (ℕ×Bundle)
  lo : Option Row
  hi : Option Row

def repair (b : Table) (s : Tree) (base h : ℕ) (p : Point) (fresh : List Row) : Window :=
  match (focusCall (key p) s).ret with
  | none => ⟨[],[],none,none⟩
  | some z => ⟨z.before.toList++[z.center]++z.after_.toList,born base h (fragment b z p fresh),
      (outside b s true z.before).ret,(outside b s false z.after_).ret⟩

def Window.ofPatch (tag : Point→ℕ) (p : Patch) : Window :=
  ⟨p.retired,p.born.map (fun c => (c.name,bundleOf tag c)),p.left.map (Row.ofPoint tag),p.right.map (Row.ofPoint tag)⟩

theorem repair_of (tag : Point→ℕ) (b : Table) (s : Tree) (ok : Valid tag b (sequence s))
    (base h : ℕ) (p : Point) (fresh : List Point) :
    repair b s base h p (fresh.map (Row.ofPoint tag))=Window.ofPatch tag (Catalog.update s base h p fresh).ret := by
  cases eq : (focusCall (key p) s).ret with
  | none => simp [repair,Catalog.update,eq,Window.ofPatch]
  | some z =>
    have valid : Valid tag b (z.before.toList++[z.center]++z.after_.toList) := fun c m => ok _ (focused eq c m)
    have l := (outside_of tag b s ok z.before).1
    have r := (outside_of tag b s ok z.after_).2
    simp only [repair,Catalog.update,eq,Window.ofPatch,fragment_of tag b z p fresh valid,born_of,l,r]
    rfl

end DCH.Parametric.Outer.Catalog.RecordCatalog
