module

public import DCH.Parametric.ChunkFocus
public import DCH.Merger.SpliceLocality

/-! The outer interval hierarchy indexes nonempty chunks by their
last primal abscissa. Lookup and replacement use the same balanced
tree as the primary root, with fresh stable names for new chunks. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog

open Kinetic ChainTree Cslib.Algorithms.Lean
open scoped Classical

structure Piece where
  name : ℕ
  first : Point
  rest : List Point
  last : Point
  endpoint : (first::rest).getLast? = some last

def Piece.points (c : Piece) := c.first::c.rest

theorem Piece.last_mem (c : Piece) : c.last ∈ c.points := List.mem_of_mem_getLast? c.endpoint

def pieces (base : ℕ) : List (List Point) → List Piece
  | [] => []
  | []::cs => pieces base cs
  | (p::ps)::cs =>
    ⟨base,p,ps,(p::ps).getLast (List.cons_ne_nil _ _),List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩::pieces (base+1) cs

theorem pieces_spec (base : ℕ) (cs : List (List Point)) (nonempty : ∀ c ∈ cs, c ≠ []) :
    (pieces base cs).map Piece.points = cs ∧ (pieces base cs).map Piece.name = List.range' base cs.length := by
  induction cs generalizing base with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases c with
    | nil => exact (nonempty [] List.mem_cons_self rfl).elim
    | cons p ps =>
      have z := ih (base+1) (fun c hc => nonempty c (List.mem_cons_of_mem _ hc))
      exact ⟨congrArg ((p::ps)::·) z.1,congrArg (base::·) z.2⟩

abbrev Tree := Option (Root Piece)
def ordered (cs : List Piece) := cs.Pairwise (fun a b => a.last.1 < b.last.1)
def key (p : Point) (c : Piece) := decide (p.1 ≤ c.last.1)

theorem key_mono {cs} (ok : ordered cs) (p : Point) : MonotoneTest (key p) cs :=
  ok.imp (fun h a => decide_eq_true ((of_decide_eq_true a).trans h.le))

theorem unique_at {α} {a : α} {xs ys pre post : List α} (old : (xs++a::ys).Nodup)
    (eq : xs++a::ys = pre++a::post) : xs=pre ∧ ys=post := by
  have preND := (List.nodup_append.mp old).2
  have preOut : a ∉ xs := fun hm => preND.2 a hm a List.mem_cons_self rfl
  have postOut := (List.nodup_cons.mp preND.1).1
  obtain ⟨h,_,e⟩ := (List.append_cons_inj_of_notMem preOut postOut).mp eq
  exact ⟨h,e⟩

theorem find_piece {L R : List Piece} {c : Piece} {p : Point} (mem : p ∈ c.points)
    (sorted : ((L++c::R).flatMap Piece.points).Pairwise (fun a b => a.1 < b.1)) :
    (L++c::R).find? (key p) = some c := by
  simp only [List.flatMap_append,List.flatMap_cons] at sorted
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp sorted
  have inside := (List.pairwise_append.mp tail).1
  have eq := (List.getLast_eq_iff_getLast?_eq_some (List.ne_nil_of_mem mem)).mpr c.endpoint
  have le : p.1 ≤ c.last.1 := by
    rw [←eq]
    have weak : c.points.Pairwise (fun a b => a.1 ≤ b.1) := inside.imp (fun h => h.le)
    exact weak.rel_getLast_of_rel_getLast_getLast mem le_rfl
  have no : L.find? (key p) = none := List.find?_eq_none.mpr (by
    intro a ha h
    have lt := cross a.last (List.mem_flatMap.mpr ⟨_,ha,a.last_mem⟩) p (List.mem_append_left _ mem)
    exact lt.not_ge (of_decide_eq_true h))
  simp [List.find?_append,no,key,le]

theorem ends_order {cs : List Piece} (strong : (cs.flatMap Piece.points).Pairwise (fun a b => a.1 < b.1)) : ordered cs := by
  apply List.pairwise_flatMap.mp strong |>.2.imp_of_mem
  intro a b _ _ allPairs
  exact allPairs a.last a.last_mem b.last b.last_mem

theorem focus_hit {s : Tree} {L R : List Piece} {c : Piece} {p : Point}
    (src : sequence s = L++c::R) (mem : p ∈ c.points)
    (sorted : ((sequence s).flatMap Piece.points).Pairwise (fun a b => a.1 < b.1)) :
    (focusCall (key p) s).ret = some ⟨L.getLast?,c,R.head?⟩ := by
  cases s with
  | none => simp [ChainTree.sequence] at src
  | some t =>
    have lookup : findLeaf (key p) t.tree = c := search_ok _ t.tree (key_mono (ends_order sorted) p) _
      (by change (sequence (some t)).find? _ = _; rw [src]; exact find_piece mem (src ▸ sorted))
    obtain ⟨pre,post,eq,found⟩ := focus3_spec (key p) t.tree
    change sequence (some t) = _ at eq
    rw [src,lookup] at eq
    rw [lookup] at found
    have nd := (ends_order sorted).imp (fun h e => h.ne (congrArg (fun x : Piece => x.last.1) e))
    obtain ⟨rfl,rfl⟩ := unique_at (src ▸ nd) eq
    exact congrArg some found

def edit (s : Tree) (target : Point) (new_ : List Piece) : TimeM ℕ Tree :=
  match s with
  | none => ⟨none,1⟩
  | some t => let z := replace t (key target) new_; ⟨z.1,z.2⟩

theorem edit_ok {s : Tree} {L R : List Piece} {c : Piece}
    (src : sequence s = L++c::R) (ok : ordered (sequence s)) (new_ : List Piece) :
    sequence (edit s c.last new_).ret = L++new_++R := by
  cases s with
  | none => simp [ChainTree.sequence] at src
  | some t =>
    have before : ∀ a ∈ L, a.last.1 < c.last.1 := by
      intro a ha; exact (List.pairwise_append.mp (src ▸ ok)).2.2 a ha c List.mem_cons_self
    have no : L.find? (key c.last) = none := List.find?_eq_none.mpr fun a ha v => (before a ha).not_ge (of_decide_eq_true v)
    have hit : findLeaf (key c.last) t.tree = c := search_ok _ _ (key_mono ok _) _
      (by change (sequence (some t)).find? _ = _; simp [src,List.find?_append,no,key])
    obtain ⟨⟨l,r,parts,changed⟩,_⟩ := replace_ok t (key c.last) new_
    change sequence (some t) = _ at parts
    rw [src,hit] at parts
    have nd := ok.imp (fun h e => h.ne (congrArg (fun x : Piece => x.last.1) e))
    obtain ⟨rfl,rfl⟩ := unique_at (src ▸ nd) parts
    exact changed

theorem edit_cost (s : Tree) (target : Point) (new_ : List Piece) :
    (edit s target new_).time ≤ 35*(sequence s).length.log2+8*new_.length+2 := by
  cases s with
  | none => change 1 ≤ _; omega
  | some t => exact (replace_ok t (key target) new_).2

end DCH.Parametric.Outer.Catalog
