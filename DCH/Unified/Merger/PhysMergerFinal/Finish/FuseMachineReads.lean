module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineReady
import Mathlib.Tactic

/-! The evidence read by a probe remains valid in any heap containing the same rows. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open Seek
variable {J : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {job : Job} {js : List Job} {old src : Data} {P : Data → Heap → Prop}

variable {z : SiteData} {value : Word} {east : Bool}

def Reads (h g : Heap) := ∀ {i row}, h.lookup i = some row → g.lookup i = some row

namespace Reads

theorem packed (inc : Reads h g) (m : Compressed x g k) :
    ∃ q, Compressed x h q ∧ Reads q k := by
  obtain ⟨q,n⟩ := Packed.exists_heap (Deep x) h
  refine ⟨q,n,?_⟩
  intro i r rd
  rw [n.lookup] at rd
  obtain ⟨row,lk,rfl⟩ := Option.map_eq_some_iff.mp rd
  exact m.read (inc lk)

theorem slot {j : Fin 10} (inc : Reads h g) (a : Slot h i j value) :
    Slot g i j value := by
  obtain ⟨_,m,v⟩ := a
  exact ⟨_,inc m,v⟩

theorem point {p : TaggedPoint} (inc : Reads h g) (a : TaggedPointRow h i p) :
    TaggedPointRow g i p := by
  obtain ⟨_,m,v⟩ := a
  exact ⟨_,inc m,v⟩

theorem header (inc : Reads h g) (a : Header h z value) : Header g z value := by
  obtain ⟨⟨_,m,v⟩,⟨_,n,w⟩,⟨_,o,p⟩,q⟩ := a
  exact ⟨⟨_,inc m,v⟩,⟨_,inc n,w⟩,⟨_,inc o,p⟩,inc.slot q⟩

theorem load (inc : Reads h g) (a : Load h east i v value) :
    Load g east i v value := by
  cases a with
  | equality a b c => exact .equality (inc.slot a) (inc.slot b) (inc.slot c)
  | edge a b c d => exact .edge (inc.slot a) (inc.slot b) (inc.slot c) (inc.slot d)
  | cut a b c d => exact .cut (inc.slot a) (inc.slot b) (inc.slot c) (inc.slot d)

theorem found (inc : Reads h g) (a : Found h east i value) : Found g east i value := by
  obtain ⟨v,back,⟨load_,eq⟩|⟨k,load_,route⟩⟩ := a
  · exact ⟨v,inc.slot back,.inl ⟨inc.load load_,eq⟩⟩
  obtain ⟨m,p,slot_,tag,loc,act,skip⟩ := route.test
  exact ⟨v,inc.slot back,.inr ⟨k,inc.load load_,⟨m,p,inc.slot slot_,inc.point tag,
    inc.point loc,fun eq => inc.slot (act eq),skip⟩⟩⟩

theorem links (inc : Reads h g) (a : Links h root d cs) : Links g root d cs := by
  obtain ⟨_,rd,get⟩ := a.header
  exact ⟨a.distinct,⟨_,inc rd,get⟩,a.forward.move (fun _ _ _ lk => ⟨_,inc lk,rfl⟩),
    a.backward.move (fun _ _ _ lk => ⟨_,inc lk,rfl⟩)⟩

theorem state (inc : Reads h g) (a : Chord.State x root h) : Chord.State x root g := by
  refine ⟨a.unique,?_,?_,?_,a.order,?_,a.marks⟩
  · intro i m
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (a.live _ m)
    exact Finmap.mem_of_lookup_eq_some (inc lk)
  · intro b
    obtain ⟨_,lk,get⟩ := a.heads b
    exact ⟨_,inc lk,get⟩
  · intro b
    refine ⟨(a.lanes b).unique,?_⟩
    intro i hi
    obtain ⟨side,virt,⟨_,lk,get⟩,_,ptr,test⟩ := (a.lanes b).cells _ hi
    exact ⟨side,virt,⟨_,inc lk,get⟩,_,inc ptr,test⟩
  intro b c mc
  obtain ⟨l,r,br,⟨one,two⟩,_,lk,get⟩ := a.guards b c mc
  exact ⟨l,r,br,⟨inc one,inc two⟩,_,inc lk,get⟩

theorem allowed (inc : Reads h g) (a : Chord.State x root h) (ok : Allowed x h) :
    Allowed x g := by
  intro v m r rd
  have live := a.live v.cache (.tail _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))))))
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp live
  cases Option.some.inj (rd.symm.trans (inc lk))
  exact ok _ m _ lk

end Reads

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
