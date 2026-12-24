module

public import DCH.Kinetic.ThreadIndex

/-! Addressed seek and physical predecessor reads. The proof connects a
cached pointer and the next pointer returned by the arena to geometric
vertices, including the first link and a query exactly at an event. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.Threaded

open ChainTree Merger JoinDelete Tournament Cslib.Algorithms.Lean

def read (s : Index) (a : Tag) : Option Tag := (s.heap a.name).bind Cell.forward

def Stored (s : Index) (a : Tag) := a ∈ sequence s.tree

theorem vertex {s S a} (rep : Rep s S) (mem : Stored s a) : a.point ∈ upperVertices S := by
  have eq := List.mem_map_of_mem (f := Tag.point) mem
  simpa [rep.keys] using eq

theorem read_ok {s S} (rep : Rep s S) (a : Tag) (mem : Stored s a) :
    match read s a with
    | none => ∀ q ∈ upperVertices S, a.point.1 ≤ q.1
    | some b => Stored s b ∧ Adjacent (upperVertices S) b.point a.point := by
  obtain ⟨l,r,src⟩ := List.append_of_mem mem
  have path : Follows s.heap (l++a::r) none := src ▸ rep.path
  have cell := follows_at path
  have got : read s a = r.head? := by simp [read,cell]
  have old : UpperChain S = (r.map Tag.point).reverse ++ a.point :: (l.map Tag.point).reverse := by
    simpa [src,List.reverse_append,List.append_assoc] using congrArg List.reverse rep.keys.symm
  have adj := (endpoints_valid _ _ _ old).prev_ok
  rw [got]
  cases r with
  | nil => exact adj
  | cons b r =>
    refine ⟨by unfold Stored; rw [src]; simp,?_⟩
    simpa [List.reverse_cons,List.getLast?_append] using adj

theorem lookup_stored {s S} (rep : Rep s S) (a : Tag) (mem : Stored s a) :
    lookup s.tree a.point = some a := by
  obtain ⟨l,r,src⟩ := List.append_of_mem mem
  exact lookup_ok src rep.ordered

/-- The coordinate search is needed only when producing a fresh located
answer. Subsequent calls take the address from the cached result. -/
def seek {s : Index} (index : ChainTree.Index) (t : ℝ) : TimeM ℕ (Option (Tag × WithTop ℝ)) :=
  let z := ChainTree.seek index t
  ⟨z.ret.bind (fun v => (lookup s.tree v.1).map (fun a => (a,v.2))),
    z.time+3*height s.tree+3⟩

def payload (z : Tag × WithTop ℝ) : Tournament.Record := (z.1.point,z.2)

theorem seek_ok {s S} (rep : Rep s S) {index : ChainTree.Index} (geom : TreeRep index S) (t : ℝ) :
    (seek (s := s) index t).ret.map payload = (ChainTree.seek index t).ret ∧
    (∀ pair ∈ (seek (s := s) index t).ret, Stored s pair.1) ∧
      (seek (s := s) index t).time ≤ 6*(S.card+1).log2+6 := by
  obtain ⟨ok,time⟩ := ChainTree.seek_ok geom t
  have ht := height_le s.tree
  rw [rep.length] at ht
  have lg := log2_mono ((chain_size S).trans (Nat.le_succ _))
  change (UpperChain S).length.log2 ≤ (S.card+1).log2 at lg
  have cost : (seek (s := s) index t).time ≤ 6*(S.card+1).log2+6 := by
    change (ChainTree.seek index t).time+3*height s.tree+3 ≤ 6*(S.card+1).log2+6; omega
  refine ⟨?_,?_,cost⟩
  all_goals cases eq : (ChainTree.seek index t).ret with
    | none => simp [seek,eq]
    | some z =>
      obtain ⟨ans,val⟩ := ok.answer z eq
      have pt : ans.line = z.1 := congrArg Prod.fst val
      obtain ⟨tag,l,r,src,stored⟩ := tag_at rep (mem_upperChain.mpr (ans.rightActive.vertex ans.stored))
      have lookupEq := lookup_ok src rep.ordered
      rw [stored,pt] at lookupEq
      first
      | exact Option.some.inj (by simp [seek,eq,lookupEq,payload,stored,pt])
      | simp [seek,eq,lookupEq,Stored,src]

/-- Erasure of a read from an already located record. This declaration
is a mathematical observation of the concrete address lookup. -/
def observe (s : Index) (p : Point) := (lookup s.tree p).bind (fun a => (read s a).map Tag.point)

theorem observe_at {s S} (rep : Rep s S) (a : Tag) (mem : Stored s a) :
    observe s a.point = (read s a).map Tag.point := by
  simp [observe,lookup_stored rep a mem]

theorem observe_ok {s S} (rep : Rep s S) (p : Point) (hp : p ∈ upperVertices S) :
    match observe s p with
    | none => ∀ q ∈ upperVertices S, p.1 ≤ q.1
    | some q => Adjacent (upperVertices S) q p := by
  obtain ⟨a,l,r,src,rfl⟩ := tag_at rep (mem_upperChain.mpr hp)
  have stored : Stored s a := by rw [Stored,src]; simp
  rw [observe_at rep a stored]
  have ok := read_ok rep a stored
  cases h : read s a with
  | none => simpa [h] using ok
  | some b => exact (by simpa only [h] using ok : Stored s b ∧ Adjacent _ _ _).2

end DCH.Kinetic.Threaded
