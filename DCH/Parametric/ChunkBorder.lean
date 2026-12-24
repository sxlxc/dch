module

public import DCH.Parametric.ChunkWindow

/-! A chunk deletion reads the two exterior boundary points without
enumerating the exterior chunks. Two optional additional descents locate
the neighbor just beyond each end of the three-chunk edit. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog

open Kinetic ChainTree Cslib.Algorithms.Lean

structure Border where
  left : List Piece
  prev : Option Piece
  next : Option Piece
  right : List Piece
  leftEdge : prev = none → left = []
  rightEdge : next = none → right = []

def Border.pre (b : Border) := b.left++b.prev.toList
def Border.post (b : Border) := b.next.toList++b.right

theorem Border.around (L R : List Piece) : ∃ b : Border, b.pre = L ∧ b.post = R := by
  cases old : L.reverse with
  | nil =>
    have eq : L = [] := List.reverse_eq_nil_iff.mp old
    cases R with
    | nil => exact ⟨⟨[],none,none,[],fun _ => rfl,fun _ => rfl⟩,eq.symm,rfl⟩
    | cons r rs => exact ⟨⟨[],none,some r,rs,fun _ => rfl,by simp⟩,eq.symm,rfl⟩
  | cons p ps =>
    have eq : L = ps.reverse++[p] := by simpa using congrArg List.reverse old
    cases R with
    | nil => exact ⟨⟨ps.reverse,some p,none,[],by simp,fun _ => rfl⟩,eq.symm,rfl⟩
    | cons q qs => exact ⟨⟨ps.reverse,some p,some q,qs,by simp,by simp⟩,eq.symm,rfl⟩

theorem Border.close (b : Border) : b.pre.getLast? = b.prev ∧ b.post.head? = b.next := by
  constructor
  · cases e : b.prev <;> simp [pre,e,b.leftEdge]
  · cases e : b.next <;> simp [post,e,b.rightEdge]

def outsideLeft (s : Tree) : Option Piece → TimeM ℕ (Option Point)
  | none => ⟨none,1⟩
  | some a =>
    let z := focusCall (key a.last) s
    ⟨(z.ret.bind Neighbors3.before).map Piece.last,z.time+2⟩

def outsideRight (s : Tree) : Option Piece → TimeM ℕ (Option Point)
  | none => ⟨none,1⟩
  | some a =>
    let z := focusCall (key a.last) s
    ⟨(z.ret.bind Neighbors3.after_).map Piece.first,z.time+2⟩

theorem exterior {s : Tree} (b : Border) (c : Piece) (src : sequence s = b.pre++c::b.post)
    (sort : ((sequence s).flatMap Piece.points).Pairwise (fun a b => a.1 < b.1)) :
    (outsideLeft s b.prev).ret = b.left.getLast?.map Piece.last ∧
      (outsideRight s b.next).ret = b.right.head?.map Piece.first ∧
      (outsideLeft s b.prev).time+(outsideRight s b.next).time ≤ 16*(sequence s).length.log2+6 := by
  have L : (outsideLeft s b.prev).ret = b.left.getLast?.map Piece.last ∧
      (outsideLeft s b.prev).time ≤ 8*(sequence s).length.log2+3 := by
    cases e : b.prev with
    | none => simp [outsideLeft,b.leftEdge e]
    | some a =>
      have look := focus_hit (c := a) (L := b.left) (R := c::b.post) (by simpa [Border.pre,e] using src) a.last_mem sort
      exact ⟨by simp [outsideLeft,look],Nat.add_le_add_right (focus_cost _ _) 2⟩
  have R : (outsideRight s b.next).ret = b.right.head?.map Piece.first ∧
      (outsideRight s b.next).time ≤ 8*(sequence s).length.log2+3 := by
    cases e : b.next with
    | none => simp [outsideRight,b.rightEdge e]
    | some a =>
      have look := focus_hit (c := a) (L := b.pre++[c]) (R := b.right) (by simpa [Border.post,e,List.append_assoc] using src) a.last_mem sort
      exact ⟨by simp [outsideRight,look],Nat.add_le_add_right (focus_cost _ _) 2⟩
  exact ⟨L.1,R.1,by omega⟩

theorem points_last (cs : List Piece) : (cs.flatMap Piece.points).getLast? = cs.getLast?.map Piece.last := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [List.flatMap_cons,List.getLast?_append,ih,show a.points.getLast? = some a.last from a.endpoint]
    cases cs with
    | nil => rfl
    | cons b cs =>
      obtain ⟨z,e⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (List.cons_ne_nil b cs))
      simp [e]

theorem points_first (cs : List Piece) : (cs.flatMap Piece.points).head? = cs.head?.map Piece.first := by
  cases cs <;> rfl

end DCH.Parametric.Outer.Catalog
