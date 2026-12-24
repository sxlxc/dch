module
public import DCH.Unified.Merger.DisjointCoreFront.SiteFrame
public import DCH.Unified.Merger.DisjointCore.ShadowBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore CertRefine
open DCH.Unified.JoinDelete (optPtr)
open TieBookWrapper (Heap Split)
open scoped Classical

variable {x : Data} {b : Bool} {r : ℕ} {h f : Heap} {z : SiteData}

def facingLine (a : BoundRec) := if a.kind = .established then a.line else none

def ShadowNeighbors (lane : List Loc) (v : Loc) (n p : Option Loc) :=
  ∃ (i : ℕ) (hi : i < lane.length), lane[i] = v ∧ lane[i+1]? = n ∧ (lane.take i).getLast? = p

def inspects (lane : List Loc) (z : SiteData) (c : ProtectedColoring z.entries.length) :=
  ∀ i : Fin z.entries.length, ∃ v n p, z.entries[i].2 = .ptr v.cache ∧ ShadowNeighbors lane v n p ∧
    c.inspect (i.val+1) =
      (Shadow.value false v n (facingLine z.lo),Shadow.value true v p (facingLine z.hi))

theorem facing_reads {tab : IncidentTable} (graph : Graph x r h)
    (cache : ∀ v ∈ x.all, f.lookup v.cache = some (cached v))
    (loc : ∀ v ∈ x.all, ∀ row, h.lookup v.addr = some row → f.lookup v.addr = some (pinned row (tab v)))
    {v n p} (adj : ShadowNeighbors (x.lane b) v n p) :
    Shadow.Facing f false v n ∧ Shadow.Facing f true v p := by
  obtain ⟨i,hi,rfl,rfl,rfl⟩ := adj
  obtain ⟨_,_,_,hp,hn,_,rd⟩ := (graph.lanes b).cells i hi
  have mv := inAll (x:=x) (b:=b) (List.getElem_mem hi)
  have more (w : Loc) (hw : w ∈ x.lane b) :
      Shadow.Cache f w ∧ ∃ row, f.lookup w.addr = some row ∧ row 2 = .ptr w.cache := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hw
    obtain ⟨_,_,_,_,_,_,lk⟩ := (graph.lanes b).cells j hj
    exact ⟨cache _ (inAll (List.getElem_mem hj)),_,loc _ (inAll (List.getElem_mem hj)) _ lk,rfl⟩
  refine ⟨⟨cache _ mv,⟨_,loc _ mv _ rd,?_⟩,?_⟩,⟨cache _ mv,⟨_,loc _ mv _ rd,?_⟩,?_⟩⟩
  · change next _ _ = _
    simp [next]
  · exact fun w hw => more w (List.mem_of_getElem? hw)
  · change prev _ _ = _
    rw [prev,← List.map_take,List.getLast?_map]
  exact fun w hw => more w (List.mem_of_mem_take (List.mem_of_getLast? hw))

theorem stored_reads
    (cache : ∀ v ∈ x.all, f.lookup v.cache = some (cached v))
    (lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line →
        l.a ∈ x.all ∧ l.b ∈ x.all ∧ f.lookup l.addr = some (lineRow l) ∧
        (∀ v ∈ l.hitA, SymbolicCreate.TaggedPointRow f v.cache v.point) ∧ (∀ v ∈ l.hitB, SymbolicCreate.TaggedPointRow f v.cache v.point)) :
    ∀ l, l ∈ facingLine z.lo ∨ l ∈ facingLine z.hi → Shadow.Stored f l := by
  intro l m
  have sub (a : BoundRec) (p : l ∈ facingLine a) : l ∈ a.line := by
    unfold facingLine at p
    split at p
    · exact p
    simp at p
  obtain ⟨a,b,lk,q,d⟩ := lines l (m.imp (sub _) (sub _))
  exact ⟨lk,cache _ a,cache _ b,q,d⟩

end DCH.Unified.Merger.DisjointCoreFront
