module

public import DCH.Unified.Merger.MergerReplace.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Probe
open SymbolicApply SplitterIO
open Color (port)
open Splitter (values)

def Line (h : Rows 10) (w : Word) (sc : SymShortcut) :=
  ∃ i prev next, w = .ptr i ∧ ShortcutRow h i sc prev next

def Colors (side : Bool) (ps : List Point) (red blue : SymShortcut)
    {n : ℕ} (c : ProtectedColoring n) :=
  ∀ i : Fin n, ∀ hi : i.val < ps.length,
    let v : TaggedPoint := ⟨ps[i.val],Seed.label side⟩
    (strictlyAbove v red,strictlyAbove v blue) = c.inspect (i.val+1)

variable {base frame h : Rows 10} {side : Bool} {ps : List Point} {xs : List Item}
    {red blue : SymShortcut} {w x : Word} {c : ProtectedColoring (values xs).length}

theorem Line.stored {s : Color.State} {i : Fin 32} (a : Line frame w red)
    (inc : Seed.Contains frame s.heap) (ptr : s.reg (port i) = w) : Color.Stored s i red := by
  obtain ⟨j,l,r,e,v,u,b,lk,f,g,pr,nx,⟨m,rd,o⟩,⟨n,read,k⟩⟩ := a
  exact ⟨j,l,r,ptr.trans e,v,u,b,inc _ _ lk,f,g,pr,nx,
    ⟨m,inc _ _ rd,o⟩,⟨n,inc _ _ read,k⟩⟩

/-- The address probed by the splitter may change, but the tagged payload
remains a reference into the immutable part of the query frame. -/
theorem oracle (data : Seed.Payloads base side ps xs) (inc : Seed.Contains base frame)
    (r : Line frame w red) (b : Line frame x blue) (colors : Colors side ps red blue c) :
    Oracle colorOracleRoutine oracleCost frame w x (values xs) c := by
  intro i s a more rr rb cur it
  have hi : i.val < xs.length := by simpa [values] using i.isLt
  have hp : i.val < ps.length := (List.Forall₂.length_eq data) ▸ hi
  obtain ⟨_,j,pay,v,lk,point⟩ := List.Forall₂.get data hi hp
  change xs[i.val].payload = .ptr j at pay
  have iv : (values xs)[i].2 = .ptr j := by
    change (values xs)[i.val].2 = _
    simp only [values,List.getElem_map,pay]
  rw [iv] at it
  obtain ⟨t,run,heap,left,right,keep⟩ := colorOracleRoutine_runs s
    (p:=⟨ps[i.val],Seed.label side⟩) cur it ⟨v,more _ _ (inc _ _ lk),point⟩
    (r.stored more rr) (b.stored more rb)
  refine ⟨t,run,heap,?_,?_,keep⟩
  · rw [← colors i hp];exact left
  rw [← colors i hp];exact right

def routine := physSplitter.query colorOracleRoutine

theorem query_runs {s : Color.State} {p : ℕ} {old : ProtectedColoring (values xs).length}
    (tree : physSplitter.closed (s.reg (port 0)) (values xs) old p h)
    (data : Seed.Payloads base side ps xs) (inc : Seed.Contains base frame)
    (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame) (shrink : old.Shrinks c)
    (r : Line frame (s.reg (port 4)) red) (b : Line frame (s.reg (port 5)) blue)
    (colors : Colors side ps red blue c) :
    ∃ t q work, routine.Runs s t work (frame.keys.card + physSplitter.C*(1+ps.length)) ∧
      Reply physSplitter.closed physSplitter.scale (values xs) c t frame q ∧
      work + (1+oracleCost)*q ≤ (1+oracleCost)*(p+physSplitter.C) := by
  have eq : (values xs).length = ps.length :=
    (List.length_map ..).trans (List.Forall₂.length_eq data)
  obtain ⟨t,q,k,run,reply,cost⟩ := physSplitter.query_runs s _ old c p h frame _ _
    tree heap dis shrink (oracle data inc r b colors)
  rw [eq] at run
  exact ⟨t,q,k,run,reply,cost⟩

end Probe

end DCH.Unified.Merger.MergerReplace
